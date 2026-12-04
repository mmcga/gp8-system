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
| Saved state | `SMODE`/`EPC` for `SYS` and faults, `IMODE` (with `SSEL`, `SPAGE`) for interrupts | A tick during a system call must not overwrite what `ERET` needs |
| Old binaries | Reassembled: `kernel.inc`'s macros change from `CALL k_...` to `SYS n` | Simpler than call-table gates, and keeps return addresses off the user stack |
| The file system's flash (pages 1–6) | Not readable in user mode | Files go through system calls |
| Tick hooks | Run in user mode: the handler `ERET`s into the hook, which ends with a `SYS` | Program code never runs in kernel mode |
| The console | Direct access stays | Speed: programs print and read keys without a system call |

## What the kernel must do

- Enter user mode to run a program: set `USP`, push the return address the
  program's top-level `RET` uses (`SSR` register 8), set `EPC` and `SMODE`,
  `ERET`.
- At `0x0080`, read `CAUSE`: a system call (`0x80 + n`) dispatches to call
  `n` and returns with `ERET`; a fault (1–9) prints the fault screen, closes
  the program's files, removes its tick hook and returns to the shell.
- Replace `k_putsi` (it reads the string after the call, in the program's
  code) and give `k_version` a name the program can read.
- Keep the private ABI cells (`0x76`–`0x7F`) for itself: programs can read
  but not write them.

A fault screen could read:

```
APPLICATION FAULT F06 write
PC B13C  ADDR 1042
```

## What the Lean model proves

`lean/Gp8/Protection.lean` proves these about every cycle in user mode, for
any devices:

| Theorem | Statement |
|---|---|
| `user_code` | `CODE` below `0xB000` is unchanged |
| `user_kstack` | Every byte on the kernel stack is unchanged |
| `user_entry` | Kernel mode is entered only at `0x0080` (`SYS` or a fault) or at `0x0008` (an interrupt) |
| `user_runs` | The machine does not stop, as long as the kernel stack has room for an interrupt |
| `user_dev` | A property of the devices that the RAM accesses the map allows, the console, the devices' own cycle and interrupt entry keep, the cycle keeps |

For the reference devices, `user_kernel_ram` applies `user_dev`: no cycle in
user mode changes the kernel's RAM banks (56–63 and 255), the private ABI
cells, the flash or the tick period. The tick's enable is not among them:
interrupt entry clears it, as the hardware's own act, not the program's.

The simulator implements the same rules, and on the 31 misbehaving programs
of `tests/sim/user.asm` the two give identical traces.

Together with proofs about the kernel's own code at `0x0080`, like the one
for `u_chkbuf`, they give guarantee 1 for the machine as a whole; guarantee
2 also needs that code to end a faulting program and return to the shell.
