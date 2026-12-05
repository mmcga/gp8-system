# Protection: the design and its reasons

spec/isa.md §12 specifies the GP-8's user mode. This page records why it
looks the way it does, what the kernel must do with it, and what it lets us
prove.

## The aim

Three guarantees:

1. A program cannot corrupt the kernel: its code, its RAM banks, its stack,
   the private ABI cells, the flash, or the tick.
2. A program that faults does not stop the machine: the kernel ends it,
   reports why, and returns to the shell.
3. A RESET at any moment does not corrupt files already written. This one is
   the kernel's job and is largely done (spec/kernel.md §4).

The machine stays a one-program computer: no multitasking, no memory
management unit. Protection is a fixed map checked by the CPU, and kernel
mode is the original machine, so the kernel changes little.

## Decisions

| Question | Decision | Why |
|---|---|---|
| The kernel's stack | A second stack of 8191 bytes, `KSTACK` | Kernel code needs deep stacks: the program loader passes whole sectors through the stack for `SCM`, more than 3.8KiB at once. A small separate stack would not do |
| Entering the kernel | One entry, `0x0080`, for `SYS` and for user faults, with `CAUSE` saying which | One entry point to check; the OS calls at `0x1010 + 8n` could not be reached by `SYS` directly anyway |
| Saved state | `SMODE`/`EPC` for `SYS` and faults, `IMODE` (with `SSEL`, `SPAGE`) for interrupts | A tick during a system call must not overwrite what `RTE` needs |
| Old binaries | Reassembled: `kernel.inc`'s macros changed from `CALL k_...` to `SYS n` | Simpler than call-table gates, and keeps return addresses off the user stack |
| The file system's flash (pages 1–6) | Not readable in user mode | Files go through system calls |
| Tick hooks | Run in user mode, only over the program: the handler `RTE`s into the hook, whose `RET` faults at a gate | Program code never runs in kernel mode, and a hook never interrupts the kernel |
| The console | Direct access stays | Speed: programs print and read keys without a system call |

## What the kernel does

Done: programs run in user mode, and one that faults ends without stopping
the machine. spec/kernel.md §3 describes the interface.

- **Call numbers.** `SYS n`, where `n` is the call's slot address divided
  by 8, plus `0x40` for the OS calls: `k_exit` is 2, `k_version` 15,
  `f_open` `0x42`, `k_uptime` `0x55`. `kernel.inc`'s `KCALL entry` macro
  computes `n`, and its macros use it, so a program writes `KCALL k_putc`
  where it wrote `CALL k_putc`. The kernel's own code keeps calling the
  slots: it includes `kernel.inc` after defining `GP8K_KERNEL`, and there
  `KCALL` is a `CALL`. The native assembler's `CALL` to an address below
  the application area assembles as the `SYS`, and `PRINT` as `SYS 7`.
- **The entry at `0x0080`**, in the core so that programs run without the
  OS: it pushes X and reads `CAUSE`. A system call checks `n` (2–15, or
  `0x42`–`0x57` while the OS runs; 1 is `k_sethook`), pushes the address
  of an `RTE` and jumps to the slot, so every call handler works unchanged.
  The boot code moved up to make room.
- **Starting a program** (the monitor's `r` and the OS's `k_exec` share
  `u_start`): kernel stack empty, `USP` 0, the exit gate `0x0000` pushed on
  the user stack, `EPC` = the start, `SMODE` = user, BANK 0, PAGE 0, then
  `RTE`.
- **Gates.** A program's top-level `RET` fetches from `0x0000` and faults
  F08 with `EPC` = `0x0000`: the program ends with exit code X, as before.
  A hook's `RET` fetches from `0x0008` likewise (below).
- **Faults** end the program with exit code `0xF0 + n` for fault `Fn`,
  through the same path as `k_exit` (files closed, hook removed); a `SYS`
  with no such call counts as `F00`. The kernel keeps `EPC` and `FADDR`, and
  the OS reports them:

  ```
  APPLICATION FAULT F06 write
  PC 6019  ADDR 0076
  ```

- **`k_putsi`** under `SYS`: the string follows the `SYS` instruction, at
  `EPC`; the call prints it and moves `EPC` past it. It tells the two
  callers apart by its return address, which for a `SYS` is the entry's
  `RTE`.
- **`k_version`**: the name it points at is in the kernel's code, so a
  program prints it with `k_puts` rather than reading it.
- **The tick hook.** `K_HOOK`, `K_TICKS` and `K_SECS` are in bank 255,
  which a program can no longer read or write: `k_sethook` (`SYS 1`, in the
  core, so programs the monitor runs have it too) registers a hook, and
  programs read the time with `k_uptime`. The handler runs the hook only
  when the tick interrupted the program, which it tells by the interrupted
  PC (the kernel's code is all below `0x6000`). It keeps the program's A,
  B and BANK in bank 255, pushes the hook gate `0x0008` on the user stack
  and `RTE`s into the hook with BANK 0, SEL 0 and PAGE 0. The hook's `RET`
  faults at the gate, and the entry goes back to the handler, which
  restores the registers and `RTI`s. A private flag says a hook is running,
  so a stray jump to `0x0008` is an ordinary fault.

  The plan was to run the hook whatever the tick interrupted, saving `EPC`
  and `SMODE` around it. But a tick can come while the entry is still
  reading `CAUSE`, or after a handler has returned to the `RTE`, so `CAUSE`
  and `FADDR` would need saving too; and a hook that faulted in the middle
  of a system call would end the program with the file system half-way
  through an update. Running it only over the program avoids both, and
  lets a hook make system calls. The cost: a program waiting in `k_getc`
  gets no hook calls until the key comes.
- **The editor, hex editor and assembler are programs in `/bin`** (done,
  in `progs/`), and the first real programs in user mode: they make their
  calls with `KCALL`. User mode fetches
  only from `0x6000` up, so tools kept in the system area would have to run
  in kernel mode. They already reach the kernel only through system calls
  and keep their data in program banks (2–55), so the port is `KCALL`,
  building them onto the disk image with the host assembler, and the shell
  finding them by its search path. The hex editor uses the text editor's
  routines, so the two ship as one program with two entry points (unless
  the shell's own commands need those routines too). This frees about
  15.6KiB of the system area for the file-system checker and checksums. A
  disk without `/bin` has no editor or assembler; the monitor's HEX loader
  stays the recovery path. The viewer stays in the OS: it uses the
  console's internals.
- **The shell's help text and some file utilities followed them** (done),
  about 2.1KiB more. `help` prints a text file instead of 851 bytes of built-in
  text. `cp`, `recv`, `df`, `write`, `touch` and `mv` use only system calls
  and become `/bin` programs. `ls`, `cd`, `pwd`, `rm`, `mkdir`, `rmdir` and
  `cat` stay built in, so the system and its scripts still work when `/bin`
  is missing or damaged. `format` (file-system internals), the `os`
  inspector (it reads the kernel's code) and the viewer stay too.

**Space.** The core (`0x0000`–`0x0FFF`) must keep working without the
OS. Moving the monitor's help text to the OS (`OS_HELP`) and the `CALL`
macro's use of `CAL` left it 560 bytes free; the entry, the program start,
the hook's gate and `k_putsi` under `SYS` took 400 of them, and refusing a
program's kernel bank (the shell's bank 61 in `u_chkbuf`, `u_callbank`) 32
more; 128 are left.

The system area is `0x1000`–`0x5FFF` and programs get `0x6000`–`0xFFFF`,
40KiB: what moving the tools to `/bin` freed, and `CAL`, went to programs.
The fault report took 256 bytes of the OS, the mount's damage checks
(spec/kernel.md §6.3) 256 more and `f_read`/`f_write` about 110; turning the viewer's constant output
and the file calls' prologue into calls won back 350, and checksums took
392 (with the viewer's report of a damaged file), and capping a sector's
count at 3580 68 more, and refusing a program's kernel bank for reads and
keeping a replaced file when the disk fills 60; it has 17 left.

## What the Lean model proves

`lean/Gp8/Protection.lean` proves these about every cycle in user mode, for
any devices:

| Theorem | Statement |
|---|---|
| `user_code` | `CODE` below `0x6000` is unchanged |
| `user_kstack` | Every byte on the kernel stack is unchanged |
| `user_entry` | Kernel mode is entered only at `0x0080` (`SYS` or a fault) or at `0x0008` (an interrupt) |
| `user_runs` | The machine does not stop, as long as the kernel stack has room for an interrupt |
| `user_dev` | A property of the devices that the RAM accesses the map allows, the console, the devices' own cycle and interrupt entry keep, the cycle keeps |

For the reference devices, `user_kernel_ram` applies `user_dev`: no cycle in
user mode changes the kernel's RAM banks (56–63 and 255), the private ABI
cells, the flash or the tick period. The tick's enable is not among them:
interrupt entry clears it, as the hardware's own act, not the program's.

The simulator implements the same rules, and on the 34 misbehaving programs
of `tests/sim/user.asm` the two give identical traces.

`lean/Gp8/Entry.lean` proves the other side of `user_entry`: what the
kernel does once it is entered at `0x0080`. For every `CAUSE`, the entry's
code goes only to the fault path, `k_sethook`, the bad-call path or the
slot of a call that exists, changing nothing a program can see but
`K_T0`. `lean/Gp8/Ustart.lean` proves the start of a program (`u_start`),
and `lean/Gp8/Tick.lean` the tick handler when the tick interrupts the
kernel. `lean/Gp8/Isolation.lean` composes them with the user-mode
theorems into one statement about the whole machine: from `u_start`, for
every program, every cycle up to its first entry into the kernel leaves
the kernel's code, stack and RAM unchanged, and that entry reaches only
`entryTarget`. That is guarantee 1 at the boundary between a program and
the kernel, with the interrupt line held low. `lean/Gp8/TickUser.lean`
and `Hook.lean` prove the tick interrupting a program: with no hook the
handler returns to it unchanged (`tick_from_user`), and with one
(`hook_cycle`) the handler enters the hook as described above and, when
the hook returns through its gate, `u_fault` and `irq_hookret` return to
the interrupted instruction with A, B, BANK, SEL, PAGE and the kernel
stack as they were. `lean/Gp8/Ticks.lean` composes these with the
user-mode theorems into isolation with ticks at any moment, on the
reference devices as they are (`isolation_ticks`), and
`lean/Gp8/UstartTicks.lean` and `EntryTicks.lean` add `u_start` before
it and the entry's dispatch after it (`ustart_ticks`, `ustart_program`,
`entry_ticks`, `entry_end`); what each call does
after its slot is still to be proved (docs/proofs.md).
