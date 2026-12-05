# The proofs

`lean/` holds about 14,000 lines of Lean 4 and 500 theorems: a model of
the GP-8, and proofs about it, about the kernel's machine code and about
the file system. This page says what they establish, what they rest on,
and what they leave out.

## Checking them

```sh
make lean      # or: cd lean && lake build   (Lean 4.36, no Mathlib; over an hour from clean)
make test      # includes the check that proved code is the kernel's
```

Every theorem is checked by the Lean kernel. None uses `sorry`, and
`#print axioms` on each shows only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`): `lean/Gp8/Axioms.lean` pins that output
for the headline theorems with `#guard_msgs`, so `lake build` fails if one
comes to depend on anything else. No proof uses `native_decide`, which
would add the compiler to what is trusted.

## Three kinds of statement

**About the CPU model** (`Cpu.lean`, `Theorems.lean`, `Opcode.lean`,
`Protection.lean`). The model is spec/isa.md, cycle by cycle, for any
implementation of the devices (`Bus`). It is checked against the C
simulator: the two produce identical instruction traces over every
simulator case (among them 34 misbehaving programs in user mode), the
kernel's boot and the programs run on the kernel, typed input included.
`make test` compares them when `bin/gp8lean` is built (`make lean`), and
says SKIP otherwise.

**About the kernel's machine code** (`Chkbuf.lean`, `Entry.lean`,
`Ustart.lean`, `Tick.lean`, `TickUser.lean`, `Hook.lean`,
`Isolation.lean`, `Ticks.lean`, `KernelTicks.lean`, `UstartTicks.lean`,
`EntryTicks.lean`, `FlashCalls.lean`, `ShortCalls.lean` and the
`Console*.lean` files). The proofs execute the
routine's bytes on the model symbolically, for every value of the state
they read. Each file holds a copy of the bytes and their address, and
`make test` fails if the built kernel differs, or if a copy does not end
at the instruction its docstring names (`run_proof_code_check` in
`tests/run_tests.c`). These are statements about the kernel as built, not
about its source or a description of it.

**About models of the kernel's algorithms** (`Checksum.lean`, `Fs/`).
`csum` is the checksum that `fs_csum` and `fs/gpfs.c` compute; the crash
model is the order of flash writes in `kernel/fs.asm`, transcribed by hand.
These prove the design right; they do not prove that the assembly follows
it.

## The CPU model

| Theorem | File | Statement |
|---|---|---|
| `decode_eq_none_iff`, `byte_of_decode`, `Op.code_lt` | Opcode | The opcode table is a bijection onto `0x00`–`0x41`; every other byte is invalid |
| `dbl_spec`, `shr_spec`, `rol_spec`, `ror_spec`, `swn_spec` | Theorems | The shifts and rotates match the specification's bit-field definitions |
| `cycle_stopped` | Theorems | A halted or faulted machine takes no cycle |
| `fault_pc` | Theorems | In kernel mode, after a fault, PC holds the address of the faulting instruction |
| `no_interrupt_after_pll`, `ret` | Theorems | `PLL` and `PPC` always run together and return to the address on the stack, leaving A, B and SEL unchanged |
| `cal`, `cal_ret` | Theorems | `CAL` pushes the address after it and jumps to `X ‖ Y`, and a `RET` at the target returns to that address with the stack depth, A, B and SEL as they were |
| `psh_pop` | Theorems | `PSH` then `POP` restores X and the stack depth, when no interrupt comes between them |
| `ramRead_ramWrite_self`, `ramRead_ramWrite_ne`, `bank1_aliases` | Theorems | On the reference devices, scratch RAM behaves as plain memory in every bank below 64 or from 128 except bank 1, where the window aliases the common area |

All but the last hold for any implementation of the devices.

## The three guarantees

The project aims at three guarantees (README, "Roadmap").

**1. A program cannot corrupt the kernel.**

| Theorem | File | Statement |
|---|---|---|
| `user_code`, `user_kstack`, `user_entry`, `user_runs` | Protection | Every cycle in user mode leaves the code below `0x6000` and the kernel stack unchanged, enters the kernel only at `0x0080` or `0x0008`, and does not stop the machine |
| `user_kernel_ram` | Protection | On the reference devices, no such cycle changes the kernel's RAM, the flash or the tick period |
| `entry` | Entry | From `0x0080`, for every `CAUSE`, the kernel goes only to the fault path, `k_sethook`, the bad-call path or a call that exists, keeping BANK, SEL, EPC, SMODE, the code and the RAM cells below `0x80` other than `K_T0`; A, B, PAGE and other RAM are not stated |
| `u_start`, `u_start_user` | Ustart | Starting a program enters user mode at its start with an empty kernel stack and the exit gate on its stack |
| `isolation` | Isolation | Composed: from `u_start`, for every program and every cycle up to its first entry into the kernel, the kernel's code, stack and RAM are unchanged, and the entry reaches only `entryTarget` (the tick held off) |
| `isolation_ticks` | Ticks | On the reference devices as they are, with the tick free to arrive between any two instructions, from a program in user mode with an empty kernel stack and the proved routines in place (`KernelCode`): up to the program's first entry into the kernel for a reason of its own (call, fault, exit), each step is the program or its hook running with the kernel intact, or the kernel handling a tick or the hook's return and coming back to one of those; that entry finds the kernel intact. Nothing is stated after it |
| `ustart_ticks`, `ustart_program` | UstartTicks | The same for `u_start`, from `ustartAddr` with room on the kernel stack: with ticks at any moment, each step is u_start running as it does without ticks (`Sim` to a state of that run) or the kernel handling a tick; a state related to that run's end is the program's start (user mode at `hi ‖ lo`, kernel stack empty, `k_fault` 0, RAM as before apart from `k_fault` and the tick's cells), from which `isolation_ticks` holds. A run that ticks so often that u_start never ends is allowed: the statement then says only that it is still in u_start |
| `entry_ticks`, `entry_end` | EntryTicks | The same for the entry at `0x0080`, with room for three bytes and a tick on the kernel stack: with ticks at any moment each step is the entry running as without ticks, or a tick; a state related to that run's end is at `entryTarget`, with the frame `entry` states |
| `sim_execute`, `tick_kernel_dev`, `kernel_ticks` | Transparent, KernelRuns | A tick that interrupts the kernel leaves it in a state related (`Sim`) to the one it interrupted, and from related states a pure instruction (no console I/O, flash, `IEM`, `RTI`, `PPC`, device register or tick cell) gives related states; so any run of kernel code whose states are `Ready` runs alike with ticks |
| `fwrite_call`, `ferase_call` | FlashCalls | From its slot to the program (the tick held off, on the reference devices), `k_fwrite` programs only the byte at page 7 : `K_P` and `k_ferase` erases only a sector of page 7; another page is refused with `E_RANGE` and the flash unchanged. Either way no flash byte outside page 7 changes, no SRAM cell but `K_SAVBANK` and `K_A`, and not the code |
| `fread_call`, `version_call`, `kbhit_call`, `getc_call` | ShortCalls | From the slot to the program, each returns what spec/kernel.md says and changes no SRAM cell but the common cells it names, no flash and not the code (`k_getc` with an input byte waiting) |
| `putc_plain` (from `putc_wrap` and `conbyte_plain`) | ConsoleByte | `k_putc` of a printable character, through `i_cout`, `OS_CONPUT` and the console (`con_put`, `con_print`, `scr_put`, `con_sync`), with the console in its ordinary state and room in the output queue: the character goes into the screen copy at the cursor, which stays on the screen, and no SRAM changes outside the console's bank but `K_SAVBANK` and `K_LAST` |
| `conbyte_*` | ConsoleCtl, ConsoleByte | Each path through `con_byte` from any state there: returns to `con_put` with what the call's wrapper needs (`ConExit`), sets the console's state as the code says (for ESC Y's column, the cursor clamped to row 7, column 31) and changes no SRAM outside the console's bank but, for a printable character, its screen cell |
| `u_chkbuf_safe`, `chkbuf_no_kernel_bank` | Chkbuf | The buffer check every call makes accepts a buffer only if every byte is one a call may write; when a program calls, never in a kernel bank |
| `tick_kernel` | Tick | The tick, interrupting the kernel, returns with A, B, SEL, PAGE, BANK, SP and the stack below it, EPC, SMODE, CAUSE, FADDR, the code, the user stack and the fault state as they were, changing only the tick's cells. LAT, IR, IMODE, SSEL, SPAGE and the stack cells above SP are not stated |
| `tick_from_user` | TickUser | The tick, interrupting a program with no hook, returns to it with the same registers, the program's stack and the kernel stack below its pointer as they were |
| `tick_hook`, `hook_return`, `hook_cycle` | TickUser, Hook | With a hook set, the handler enters the hook in user mode behind a gate; if the hook stays in user mode until it returns through the gate, the kernel returns to the interrupted instruction with A, B, BANK, SEL, PAGE and the kernel stack as they were. A system call from the hook is an entry into the kernel, not covered |

**2. A program that crashes does not crash the computer.** `user_runs`: a
cycle in user mode never stops the machine; a fault enters the kernel at
`0x0080`, and `entry` takes it to the fault path (`CAUSE` < `0x80` goes to
`uFault`).

**3. A RESET does not corrupt files already written.** Each `*_crash`
theorem: from a well-formed file system, a RESET after any number of an
update's writes, then the repair the kernel makes, leaves a well-formed
file system in which every file reads as before the update or after it.

| Update | Theorems (`Fs/`) |
|---|---|
| Replacing a file (`f_close`) | `replace_atomic`, `replace_crash` |
| Deleting | `delete_atomic`, `delete_crash` |
| Renaming or moving | `rename_atomic`, `rename_crash` |
| Writing a new file | `create_atomic`, `create_done`, `create_crash`: the file reads as a prefix of what was written, since its entry exists from `f_open` |
| Compacting the table | `compact_atomic`, `compact_done`: mounting finds the old table or the compacted one, which reads the same and stays well formed |
| The repair | `repair_ok`: kills superseded entries, finishes a last sector's count, erases unreachable sectors; the result is well formed and reads as before |

`Checksum.lean` proves what the data-sector checksum detects: any one
changed byte, a swap of two different bytes an odd distance apart, a
corrupted count byte over the same data; and exactly which two-byte changes
it misses, with examples.

## What is not proved

- **Ticks around a program's run.** `isolation_ticks` lets the tick
  arrive at any moment while a program (or its hook) runs, on the
  reference devices as they are: the code proofs are stated for any bus
  that requests no interrupt while a property `Q` holds (`tick_return_q`
  and the other `_q` theorems), and on the reference devices `Q` is "the
  enable is off", which interrupt entry makes true and only `RTI` undoes.
  `u_start` before it is proved with ticks too (`ustart_ticks`,
  `ustart_program`), as two statements: the run reaches the program's
  start, and `isolation_ticks` holds from there. The entry's dispatch
  after an exit is proved with ticks too (`entry_ticks`, `entry_end`).
  These are separate statements that meet at the program's start and at
  `0x0080`, not one theorem over the whole run, and what a call does
  after its slot is not covered.
- **System calls after their slot.** `u_chkbuf` is proved, and so are
  `k_fwrite` and `k_ferase` from their slots to the program
  (`fwrite_call`, `ferase_call`, with the tick held off), and so are
  `k_fread`, `k_version`, `k_kbhit` and `k_getc` (`ShortCalls.lean`), and
  `k_putc` of a printable character through the OS console in its
  ordinary state (`putc_plain`). Of the console's handling of a byte
  (`con_byte`), the printable character, NUL, BEL, CR, BS, TAB with no
  wrap pending, ESC and every state of the escape sequences but ESC K and
  an unknown code after ESC are proved (`ConsoleCtl.lean`), each on any
  state at `con_byte`, so with `putc_wrap` each is a `k_putc`; ESC Y's
  column (`conbyte_esc_col`) is where the console keeps its cursor on the
  screen. The newline above the last row is proved too (LF, and a print
  or TAB with a wrap pending, `ConsoleNewline.lean`), and so are the two
  paths with loops over the screen copy, proved by induction: ESC K, whose
  loop clears the rest of a row (`conbyte_esc_k`, `ConsoleLoop.lean`),
  and FF, which clears every row (`conbyte_ff`, `ConsoleFF.lean`; it asks
  for four more bytes of stack than the other paths, as it calls two
  levels deeper). Not proved: the newline on the last row, which scrolls
  and redraws the display (more bytes than the output queue holds),
  capture, the other printing calls, line input and the file system
  calls; they are tested. The fault path after `uFault` is
  tested.
- **The file system's machine code.** The crash theorems are about the
  transcribed order of writes, not about `fs.asm`. `Fs/Trace.lean` ties
  the two together on examples: for a replace, a new file of one sector and
  one of two, a delete and a rename, `make test` logs the kernel's flash
  writes (`gp8 --flash-log`) and checks they are the lines recorded there,
  and `decide` proves the model makes the same writes for the same slots
  and sectors. A line names a write's kind, its slot or sector, a link's
  target and a count, but not the id, parent, type or name written, nor
  the data bytes. That checks the order on those runs, not on every run;
  compaction is not among them.
- **The devices.** The reference devices (`Devices.lean`) are a model;
  `CommonRam`, `KfaultRam` and `TickRam` state exactly what the code proofs
  need of RAM, and the reference devices are proved to provide it.

## Files

| File | Contents |
|---|---|
| `Basic`, `Opcode`, `Machine`, `Cpu`, `Devices` | The model |
| `Theorems` | The CPU: opcodes, shifts, faults, `CAL`/`RET`, `PSH`/`POP`, RAM |
| `Steps` | `run`, `CodeAt`, and lemmas for executing code |
| `Protection` | User mode |
| `Chkbuf`, `Entry`, `Ustart`, `Tick`, `TickUser`, `Hook` | Kernel routines, from their bytes |
| `Isolation` | The whole machine, from a program's start to its first kernel entry, the tick held off |
| `Anchors`, `Ticks` | The same with ticks at any moment: `run_anchors`, `anchor_step`, `isolation_ticks` |
| `Transparent`, `KernelTicks`, `KernelRuns`, `UstartTicks`, `EntryTicks` | Kernel code with ticks at any moment: `sim_execute`, `tick_kernel_dev`, `kernel_ticks`; `u_start` (`ustart_ticks`, `ustart_program`); the entry (`entry_ticks`, `entry_end`) |
| `FlashCalls` | `k_fwrite` and `k_ferase`, from their bytes |
| `ShortCalls` | `k_fread`, `k_version`, `k_kbhit`, `k_getc`, from their bytes |
| `ConsolePutc`, `ConsoleByte` | `k_putc` of a printable character through the OS console, from its bytes: the call's wrapper once (`putc_wrap`), and the console's handling of the byte (`conbyte_plain`) on any state at `con_byte` |
| `ConsoleCtl` | The console's control codes and escape sequences, path by path (`conbyte_cr`, `conbyte_bs`, `conbyte_tab`, `conbyte_esc_col`, ...) |
| `ConsoleNewline` | The newline on rows 0-6: LF, and a print or TAB with a wrap pending |
| `ConsoleLoop` | `scr_clreol`'s loop over a row of the screen copy: one pass (`clreol_step`) and, by induction with an invariant (`ClrInv`), the whole loop (`ClrInv.loop`); ESC K with it (`conbyte_esc_k`); `scr_clear`'s loop over the rows, each row a call of `scr_clreol` (`clear_step`, `clear_last`, `ClearRows.loop`) |
| `ConsoleFF` | FF (`conbyte_ff`): its prefix (`ff_head`, with the output queue's room apart, `ff_head_room`), `scr_clear`'s loop, and its tail (`ff_tail`) |
| `Axioms` | `#guard_msgs` on the headline theorems' axioms |
| `Checksum` | The data-sector checksum |
| `Fs` and `Fs/` | The file system's crash safety: `Flash`, `Mount`, `Inv`, `Ops`, `Repair`, `Replace`, `Delete`, `Rename`, `Create`, `Compact`; `Trace` checks the model's writes against the kernel's |
