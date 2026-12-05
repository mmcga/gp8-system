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
  the kernel's own machine code, and about the file system's crash safety:
  about 14,000 lines and 500 theorems, without Mathlib, with no `sorry`,
  and on Lean's three standard axioms only ([docs/proofs.md](docs/proofs.md)).

## What is proved

The machine is designed for three guarantees: a program cannot corrupt the
kernel, a program that crashes does not crash the computer, and a RESET at
any moment does not corrupt files already written. The proofs establish
them at three levels. [docs/proofs.md](docs/proofs.md) states each theorem,
what it rests on, and what is not proved.

**The CPU.** `lean/Gp8/Cpu.lean` is the instruction set of
[spec/isa.md](spec/isa.md), cycle by cycle, and it runs the same
instruction traces as the C simulator on every simulator case, the
kernel's boot and programs running on the kernel. For any implementation
of the devices, every cycle a program runs in user mode leaves the
kernel's code and stack unchanged, enters the kernel only at its two entry
points, and never stops the machine: a fault enters the kernel instead
(`user_code`, `user_kstack`, `user_entry`, `user_runs`). On the reference
devices it also leaves the kernel's RAM, the flash and the tick period
alone (`user_kernel_ram`).

**The kernel's machine code**, run symbolically on the model from its
bytes in the built kernel image. `make test` checks that each copy of the
bytes in the proofs is the kernel's, so these are statements about the
kernel as built.

- The entry at `0x0080`, where every system call and fault arrives, goes
  only where it should (`entry`), and the buffer check every call makes
  accepts only buffers a call may write (`u_chkbuf_safe`,
  `chkbuf_no_kernel_bank`). Starting a program, the timer tick and a
  program's tick hook return as they should (`u_start`, `tick_kernel`,
  `tick_from_user`, `hook_cycle`).
- Put together: from a program's start to its first kernel entry, the
  kernel's code, stack and RAM are unchanged (`isolation`). The same holds
  with the tick free to arrive between any two instructions
  (`isolation_ticks`), and the kernel's own runs before and after it,
  `u_start` and the entry's dispatch, are proved with ticks too
  (`ustart_ticks`, `entry_ticks`).
- System calls, from their slots back to the program: the raw flash calls
  write only flash page 7 (`fwrite_call`, `ferase_call`), and `k_fread`,
  `k_version`, `k_kbhit`, `k_getc` and `k_putc` do what
  [spec/kernel.md](spec/kernel.md) says and change only what they name.
  `k_putc` goes through the OS console, proved path by path
  (`putc_plain`, `conbyte_*`), with its loops over the screen copy proved
  by induction (`conbyte_esc_k`, `conbyte_ff`). Each proved path through
  the console's byte handler writes no RAM outside the console's bank but
  its screen copy, and ESC Y clamps the cursor to the screen
  (`conbyte_esc_col`).

**The file system**, on a model of the kernel's order of flash writes: from
a well-formed file system, a RESET after any number of the writes of a
replace, delete, rename, new file or table compaction, followed by the
repair the kernel makes when it mounts, leaves a well-formed file system in
which every file reads as before the update or as after it
(`replace_crash`, `delete_crash`, `rename_crash`, `create_crash`,
`compact_atomic`, `repair_ok`). The data-sector checksum detects any one
changed byte, and exactly which two-byte changes it misses
(`csum_one`, `csum_two_iff`).

**Not proved** (each is tested instead): the file-system calls, line
input, the console's scroll and the other printing calls; the file
system's machine code, whose crash model is checked against the kernel's
flash writes on five runs rather than proved; and a single theorem over a
whole run with ticks, which today is separate statements that meet at the
program's start and at `0x0080`, with the system calls proved with the tick
held off.

**Trust.** Every theorem is checked by Lean's kernel.
`lean/Gp8/Axioms.lean` pins `#print axioms` for the headline theorems, so
the build fails if one comes to depend on `sorry`, `native_decide` or
anything but `propext`, `Classical.choice` and `Quot.sound`. Beyond Lean,
the proofs trust the model: that it is the CPU of the specification (it is
checked against the C simulator by traces, not proved) and, where a
theorem says so, the reference devices.

### Where to start reading

| File | What it shows |
|---|---|
| [lean/Gp8/Cpu.lean](lean/Gp8/Cpu.lean) | The model: one cycle of the CPU |
| [lean/Gp8/Protection.lean](lean/Gp8/Protection.lean) | User mode, for any devices: `user_code`, `user_runs` |
| [lean/Gp8/Entry.lean](lean/Gp8/Entry.lean) | A kernel routine proved from its bytes: the entry at `0x0080` |
| [lean/Gp8/Isolation.lean](lean/Gp8/Isolation.lean), [Ticks.lean](lean/Gp8/Ticks.lean) | The composed theorems, without and with ticks |
| [lean/Gp8/ConsoleLoop.lean](lean/Gp8/ConsoleLoop.lean) | Loops in machine code, by induction with an invariant |
| [lean/Gp8/Fs/Replace.lean](lean/Gp8/Fs/Replace.lean) | Crash safety of replacing a file |

## Build and test

```sh
make            # bin/gp8, bin/gp8asm, bin/gp8dis, bin/gp8fs
make kernel     # bin/kernel.bin, bin/kernel.lst
make image      # bin/gp8.img: the kernel and the programs in /bin, to boot
make test       # the whole test suite
make lean       # the Lean model and proofs (Lean 4.36, via elan), bin/gp8lean
```

On Windows, use `mingw32-make` (with `CC=gcc` if `cc` is not available).
Everything builds into `bin/`. The C tools and `make test` take a few
minutes; checking every proof from a clean checkout (`make lean`) takes
over an hour, most of it the console's proofs, which run long
symbolic executions. `make test` compares the Lean model's traces with
the simulator's only when `bin/gp8lean` is built, and says SKIP otherwise.

```sh
bin/gp8asm program.asm -o program.bin -l program.lst
bin/gp8 program.bin --trace
bin/gp8dis program.bin
bin/gp8 bin/kernel.bin --type 'mon\ri\r'     # boot the kernel, open the monitor

# a flash image: the kernel and a file system with a program and a file
bin/gp8fs image -o disk.bin --file /bin/hello=tests/image/hello.asm --file /notes=README.md
bin/gp8 disk.bin --type 'hello\rls\r'
```

(In Git Bash on Windows, set `MSYS_NO_PATHCONV=1` so that `/bin/hello`
reaches `gp8fs` as written.)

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
- **The proofs' code:** `make test` checks every copy of kernel bytes in
  the proofs, and the address it starts at, against the built kernel and
  its listing.

## How this was built

I designed the GP-8: its instruction set, its memory and bank layout and its
devices, and a circuit board to build it on. The board has not been built yet, and its
design is not yet in this repository. The machine began as an earlier
project with a Python simulator and assembler and the GP8K kernel.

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
   into the kernel and through the entry's dispatch; the flash calls,
   the short calls and `k_putc` through the console, from their slots back
   to the program; the checksum; on a model of the kernel's order of
   flash writes, RESET at any point of a replace, delete, rename, new file
   or table compaction. Next: the console's scroll, line input and the
   file-system calls, and the file system's crash model checked against
   the kernel on more than the five runs it is now
   ([docs/proofs.md](docs/proofs.md)).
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

## License

MIT: see [LICENSE](LICENSE).
