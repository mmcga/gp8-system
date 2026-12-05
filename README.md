# GP-8

The GP-8 is an 8-bit computer with two accumulators, a separate hardware
stack, banked RAM and a 512KiB flash. This repository specifies it and
builds its software up from the instruction set:

- **Specifications** of the instruction set, the assembly language and the
  kernel interface.
- **A cycle-exact simulator, an assembler, a disassembler and a flash image
  builder** in C99, with no other dependencies.
- **GP8K,** the resident kernel and operating system: file system, shell
  and a recovery monitor, with editors, a native assembler and file
  utilities as programs on its disk. Programs run in user mode: one that
  faults is ended and reported, and the system carries on.
- **A Lean 4 model of the CPU** with machine-checked proofs about it, about
  the kernel's own machine code, and about the file system's crash safety
  ([docs/proofs.md](docs/proofs.md)).

## Build and test

```sh
make            # bin/gp8, bin/gp8asm, bin/gp8dis, bin/gp8fs
make kernel     # bin/kernel.bin, bin/kernel.lst
make image      # bin/gp8.img: the kernel and the programs in /bin, to boot
make test       # the whole test suite
make lean       # the Lean model and proofs (needs Lean 4.36), bin/gp8lean
```

On Windows, use `mingw32-make` (with `CC=gcc` if `cc` is not available).
Everything builds into `bin/`.

```sh
bin/gp8asm program.asm -o program.bin -l program.lst
bin/gp8 program.bin --trace
bin/gp8dis program.bin
bin/gp8 bin/kernel.bin --type 'mon\ri\r'     # boot the kernel, open the monitor

# a flash image: the kernel and a file system with a program and a file
bin/gp8fs image -o disk.bin --file /bin/hello=tests/image/hello.asm --file /notes=README.md
bin/gp8 disk.bin --type 'hello\rls\r'
```

## Layout

| Path | Contents |
|---|---|
| `spec/` | The specifications |
| `sim/` | The simulator |
| `asm/` | The assembler and disassembler |
| `lib/` | The assembler's standard macros, and shared definitions |
| `kernel/` | The GP8K kernel and resident OS |
| `progs/` | The system's programs for `/bin`: editors, assembler, file utilities |
| `fs/` | The flash image builder, and the file system's format on the host |
| `lean/` | The Lean model of the CPU, and the proofs |
| `tests/` | The test runner and its recorded outputs |
| `docs/` | Notes on working on the sources |

## Documentation

| Document | Contents |
|---|---|
| [spec/isa.md](spec/isa.md) | The instruction set and the machine, cycle by cycle |
| [spec/asm.md](spec/asm.md) | The assembly language and its tools |
| [spec/kernel.md](spec/kernel.md) | The kernel: memory layout, boot, system calls, monitor |
| [docs/assembler.md](docs/assembler.md) | How the assembler sources are organized |
| [docs/kernel.md](docs/kernel.md) | How the kernel sources are organized, built and run |
| [docs/testing.md](docs/testing.md) | The test suite |
| [docs/proofs.md](docs/proofs.md) | The Lean proofs: what they establish, what they rest on, what they leave out |

## How it is checked

- **Simulator, assembler and disassembler:** `make test` compares their
  output with recorded results, round-trips every assembled program through
  the disassembler, and boots the kernel.
- **Flash images:** `make test` builds images, boots them, runs programs
  from the disk, and reads back what the kernel wrote. The builder writes
  the kernel's format, checksums included, and the kernel reads it.
- **The Lean model and the C simulator** produce identical instruction
  traces, including tens of thousands of instructions of kernel boot, 34
  misbehaving programs on a test kernel, and the kernel running programs
  in user mode: their system calls, faults and tick hooks.
- **Proved in Lean** (`lean/Gp8`), for any implementation of the devices:
  - the opcode table is a bijection onto `0x00`–`0x41`; every other byte is
    invalid;
  - the shifts and rotates match the specification's bit-field definitions;
  - a halted or faulted machine takes no cycle;
  - in kernel mode, after a fault, PC holds the address of the faulting
    instruction;
  - `PLL` and `PPC` always run together and return to the address on the
    stack, leaving A, B and SEL unchanged;
  - `CAL` pushes the address after it and jumps to `X ‖ Y`, and a `RET` at
    the target returns to that address with the stack depth, A, B and SEL
    as they were;
  - `PSH` then `POP` restores X and the stack depth, when no interrupt comes
    between them.

  And for the reference devices: scratch RAM behaves as plain memory in
  every bank below 64 or from 128 except bank 1, where the window aliases
  the common area.

- **Proved in Lean about user mode** (`lean/Gp8/Protection.lean`): every
  cycle a program runs, for any implementation of the devices,
  - leaves the code RAM below `0x6000`, the kernel's code, unchanged;
  - leaves everything on the kernel stack unchanged;
  - enters kernel mode only at `0x0080` (a system call or a fault) or at
    `0x0008` (the tick);
  - never stops the machine, as long as the kernel stack has room for an
    interrupt: a program that faults enters the kernel instead.

  And for the reference devices, it changes none of the kernel's RAM banks
  (56–63 and 255), the private ABI cells, the flash or the tick period.

- **Proved in Lean about the kernel's own machine code**, executed on the
  CPU model from its bytes in the kernel image, with no interrupt taken
  while it runs:
  - the kernel entry `u_entry` at `0x0080` (`lean/Gp8/Entry.lean`), where
    every system call and every fault of a program arrives: for every
    `CAUSE`, accumulator and SEL it goes only to the fault path,
    `k_sethook`, the bad-call path or the slot of a call that exists (with
    its `RTE` pushed for the call's return), in kernel mode with the stack
    pointer each target expects, and on the way it keeps BANK, SEL, EPC,
    SMODE, the code and the RAM cells below `0x80` other than `K_T0` (the
    program's ABI cells among them). A, B, PAGE and the rest of RAM are not
    in the statement. The `RTE` returns to `EPC` in the saved mode. Its
    model of RAM holds for the reference devices;
  - the buffer check `u_chkbuf` (`lean/Gp8/Chkbuf.lean`), which every
    system call runs before it writes into its caller's RAM: for every
    start, length, bank and SEL it returns to its caller with the stack,
    SEL and BANK as they were, and it accepts a buffer only if every byte
    of it is a cell a call may write: never an ABI cell, and, when a
    program calls, never a kernel bank (`chkbuf_no_kernel_bank`);
  - the raw flash calls `k_fwrite` and `k_ferase` (`lean/Gp8/FlashCalls.lean`),
    from their slots to the program: they write or erase only on flash
    page 7 (any other page is refused with `E_RANGE`), so no flash byte
    of pages 0-6, the kernel's and the file system's, changes, and they
    change no RAM but `K_SAVBANK` and `K_A`. The erase's 25000-cycle wait
    is proved, not assumed. `lean/Gp8/ShortCalls.lean` does the same for
    `k_fread`, `k_version`, `k_kbhit` and `k_getc`, and
    `lean/Gp8/ConsoleByte.lean` follows `k_putc` of a printable character
    through the OS console: it lands in the screen copy at the cursor and
    changes nothing outside the console's bank but two common cells.
    `lean/Gp8/ConsoleCtl.lean` adds the control codes NUL, BEL, CR, BS and
    TAB and the escape sequences (ESC Y clamps the cursor to the screen),
    `ConsoleNewline.lean` the newline above the last row, and
    `ConsoleLoop.lean` ESC K and `ConsoleFF.lean` FF, whose loops over the
    screen copy are proved by induction;
  - the program start `u_start` (`lean/Gp8/Ustart.lean`): it enters user
    mode at the program's start with the kernel stack empty and the exit
    gate on the program's stack;
  - the tick handler (`lean/Gp8/Tick.lean`, `TickUser.lean`): when the
    tick interrupts the kernel, or a program with no hook, it counts the
    hundredth and returns with A, B, SEL, PAGE, BANK, the stack pointers
    and the cells below them, EPC, SMODE, CAUSE, FADDR and the code as they
    were (not stated: LAT, IR, IMODE, SSEL, SPAGE, and stack cells above
    the pointer, which the handler uses);
  - a program's tick hook (`lean/Gp8/Hook.lean`): the handler enters the
    hook in user mode with a gate on the program's stack, and when the
    hook returns through the gate, `u_entry`, `u_fault` and the handler
    return to the interrupted instruction with A, B, BANK, SEL, PAGE and
    the kernel stack as they were, if the hook stays in user mode until
    it returns through the gate (a system call from the hook is an entry
    into the kernel, outside this theorem).

  `lean/Gp8/Isolation.lean` puts these together with the user-mode
  theorems: from `u_start`, for every program, every cycle up to its first
  entry into the kernel leaves the kernel's code, stack and RAM unchanged,
  and that entry reaches only the places `entry` allows.
  `lean/Gp8/Ticks.lean` proves the same with the tick free to arrive at
  any moment, on the reference devices as they are, from a program in
  user mode with an empty kernel stack and the proved routines' bytes in
  place (`KernelCode`): up to the program's first entry into the
  kernel for a reason of its own (a system call, a fault, the exit), every
  step is the program or its hook running with the kernel intact, or the
  kernel handling a tick or the hook's return, which it finishes; and
  that entry finds the kernel intact. Nothing is stated after it.
  `lean/Gp8/UstartTicks.lean` adds `u_start` with ticks at any moment: a
  tick that interrupts the kernel leaves it in a state that runs its next
  instruction as before (`sim_execute`, `tick_kernel_dev`), so u_start's
  run with ticks follows its run without them, handling ticks on the way,
  and if it ends, it ends at the program's start from which `isolation_ticks`
  holds (`ustart_ticks`, `ustart_program`). `lean/Gp8/EntryTicks.lean`
  does the same for the entry at `0x0080`: with ticks, every path of its
  dispatch reaches where `entry` says, with the same frame
  (`entry_ticks`, `entry_end`). `make test` checks that the
  bytes the proofs are about are the ones in the kernel that is built.

- **Proved in Lean about the file system** (`lean/Gp8/Fs`), on a model of
  the kernel's order of flash writes: from a well-formed file system, a
  RESET after any number of the writes of a replace, delete, rename or
  table compaction, followed by the kernel's repair, leaves a well-formed
  file system in which every file reads as before the update or as after
  it; a new file reads as a prefix of what was written. And
  (`lean/Gp8/Checksum.lean`) the data-sector checksum detects any one
  changed byte, any swap of two different bytes an odd distance apart, and
  exactly which two-byte changes it misses.

  Every proof is checked by the Lean kernel and uses only the standard
  axioms. [docs/proofs.md](docs/proofs.md) says what each kind of proof
  rests on and what is not proved.

## How this was built

I designed the GP-8: its instruction set, its memory and bank layout and its
devices, and a circuit board to build it on. The board has not been built
yet, and its design is not yet in this repository. The machine began as an earlier project with a Python simulator
and assembler and the GP8K kernel.

This repository was written with AI assistance, under my direction.

## Roadmap

The aim is a machine with three guarantees: a program cannot corrupt the
kernel, a program that crashes does not crash the computer, and a RESET at
any moment does not corrupt files already written.

1. **Kernel correctness.** Audit and test every system call and command;
   fixes so far are listed below.
2. **A protected CPU.** A user and a kernel mode, separate stacks, memory
   protection for the kernel's code, RAM banks and devices, and faults that
   the kernel can recover from. Done in the specification
   ([spec/isa.md](spec/isa.md) §12), the simulator and the Lean model, with
   the protection properties above proved; design notes in
   [docs/protection.md](docs/protection.md).
3. **The kernel on the protected CPU:** system calls through a single entry,
   checked pointers, and a program that faults ends without stopping the
   machine. Done: programs run in user mode and call the kernel with `SYS`
   ([spec/kernel.md](spec/kernel.md) §3), and the OS reports a fault and
   carries on.
4. **File-system hardening:** a consistency checker and checksums. Done: a
   file is replaced only when its new contents are complete; tests press
   RESET at chosen points of file writes, table compactions and editor
   saves (`--reset-after-writes`); and mounting names damaged and lost
   files and erases no data while there is damage
   ([spec/kernel.md](spec/kernel.md) §6.3); and each data sector carries a
   checksum, checked before its data is read or run (§6.2).
5. **Proofs.** The kernel's own machine code, proved against its
   specification on the Lean CPU model, and the file system's crash
   safety. Done: `u_chkbuf`, the kernel entry, `u_start`, the tick
   handler and the tick hook's round trip from their bytes, composed into
   an isolation theorem from `u_start` with the tick held off, and one
   with ticks at any moment from `u_start` to the program's first entry
   into the kernel and through the entry's dispatch;
   the checksum; on a model of the kernel's order of flash writes, RESET
   at any point of a replace, delete, rename, new file or table
   compaction. Next: the
   system calls after their slots, and the file system's
   crash model checked against the kernel on more than the five runs it
   is now ([docs/proofs.md](docs/proofs.md)).
6. **The FPGA design and the circuit board.**
7. **Toolchain, libraries and applications:** the standard libraries,
   BASIC, Forth, the shell utilities and games.

The three deviations from [spec/kernel.md](spec/kernel.md) found when the
kernel was imported are fixed, each with a test that fails on the kernel
before the fix: [#1](https://github.com/mmxdddd/gp8-system/issues/1),
[#2](https://github.com/mmxdddd/gp8-system/issues/2) and
[#3](https://github.com/mmxdddd/gp8-system/issues/3). A later review found
six more. [#4](https://github.com/mmxdddd/gp8-system/issues/4),
[#5](https://github.com/mmxdddd/gp8-system/issues/5),
[#6](https://github.com/mmxdddd/gp8-system/issues/6),
[#7](https://github.com/mmxdddd/gp8-system/issues/7),
[#8](https://github.com/mmxdddd/gp8-system/issues/8) and
[#9](https://github.com/mmxdddd/gp8-system/issues/9) are fixed too, each
with a test that fails before the fix; the test for #9 presses RESET in the
middle of a file write.
[#10](https://github.com/mmxdddd/gp8-system/issues/10), found while fixing
[#6](https://github.com/mmxdddd/gp8-system/issues/6), was a gap in the
specification rather than a deviation: lines ended by CR LF now read as one
line each, and spec/kernel.md §3.3 says so.
