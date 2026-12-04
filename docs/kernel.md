# Working on the kernel

The kernel's interface is specified in [spec/kernel.md](../spec/kernel.md).
This page is about its sources: where things are, how to build and run it,
and how it is tested.

## Building and running

```sh
make kernel
bin/gp8 bin/kernel.bin --type 'mon\ri\r' --max 5000000
```

`make kernel` assembles `kernel/kernel.asm` into `bin/kernel.bin`, with a
listing in `bin/kernel.lst`. The example boots the image in the simulator,
enters the monitor and prints its status. `make test` builds the kernel too
(see [testing.md](testing.md)).

Booted alone, the kernel finds blank flash and starts the shell on an empty
file system. `bin/gp8fs` builds a whole flash image instead: the kernel, a
formatted file system with `/bin`, and the files given. A host file ending
in `.asm` is assembled into an executable (spec/kernel.md §6.4), with
`kernel/` on the include path:

```sh
bin/gp8fs image -o bin/disk.bin --file /bin/hello=tests/image/hello.asm --file /notes=README.md
bin/gp8 bin/disk.bin --type 'ls /bin\rhello\r'
bin/gp8 bin/disk.bin --type 'cp /notes /n2\r' --save-flash bin/after.bin
bin/gp8fs tree bin/after.bin
```

`--app FILE` puts a program (`.asm` or Intel HEX) in the application area
instead, where the monitor's `r` runs it. `-k FILE` takes another kernel
image. `gp8fs ls`, `cat` and `tree` read a flash image, including one the
simulator saved with `--save-flash`, so a test can check what the kernel
wrote. `gp8fs check` checks a whole image as the kernel would find it:
broken, looping and shared chains, lost entries and every sealed
sector's checksum (damage: exit status 1), and what a RESET left behind
(reported, since the kernel repairs it on the next write).

To see what a RESET in the middle of an update leaves, and how the kernel
repairs it, `gp8 --reset-after-writes N` presses RESET as soon as the Nth
flash byte has been programmed, then carries on with the typed input after
the warm boot. Counting programmed bytes, not instructions, keeps the
moment fixed while the kernel's code changes around it. (`--reset-after N`
counts instructions instead.) `gp8 --flash-log FILE` writes every flash
program and erase to FILE, in order: the writes those counts refer to.

## Sources

`kernel.asm` is the top-level file: the protected core, then the resident OS
it includes.

| File | Contents |
|---|---|
| `kernel.asm` | The kernel entry at `0x0080` (system calls, faults, the gates), starting programs in user mode, boot, the core's system calls, the buffer check `u_chkbuf`, tick handler, monitor and HEX loader (the core, `0x0000`–`0x0FFF`) |
| `kernel.inc` | The interface for programs: addresses, ABI cells, macros, error and key codes |
| `fscalls.asm` | File-system and process system calls |
| `fs.asm` | GPFS: the on-flash format, directories, allocation and recovery. `fs/gpfs.c` is the same format on the host |
| `console.asm` | Console output, scrolling, the screen copy and `k_edline` |
| `shell.asm` | The shell |
| `view.asm` | The viewer and disassembly display |
| `inspect.asm` | The catalog of installed components |
| `dis_tables.inc` | Opcode table for the viewer's disassembly |
| `../lib/media.inc` | Video, audio and timer register names |

The system's programs are in `progs/`, one entry file per program in
`/bin`, assembled with `kernel/` on the include path (`gp8fs image
--system`):

| File | Contents |
|---|---|
| `edit.asm`, `hexedit.asm` | The two editors: the same code, started at `ed_main` or `hx_main` |
| `edit.inc` | The text editor and the file primitives the editors share |
| `hexedit.inc` | The binary editor |
| `asm.asm`, `asm.inc`, `as_tables.inc` | The native assembler and its opcode table |
| `cp.asm`, `mv.asm`, `touch.asm`, `df.asm`, `write.asm`, `recv.asm` | File utilities |
| `util.inc` | What the utilities share: their arguments and the shell's error messages |
| `help.txt` | The shell's help text |

`as_tables.inc` and `dis_tables.inc` were generated from the opcode table by
a tool that is not in this repository yet; until it is, edit them by hand
and keep them consistent with `sim/opcodes.h`.

## The image

At import the image was 45,004 bytes and byte-for-byte identical to the
original toolchain's; the commit tagged `kernel-baseline` holds that version.
`tests/golden/kernel.bin` records the current image. Changing the kernel
changes it, so a kernel change regenerates the goldens
(`bin/run_tests --record`) after the new image and boot output have been
reviewed. Each fix comes with a test that fails before it and passes after.

A change can also shift the instruction counts in the recorded outputs by a
few instructions without changing what the kernel does:
- when a message string moves across a 256-byte page, printing it takes one
  more or one fewer step of its 16-bit pointer increment;
- when code on a common path gains or loses an instruction, the 10ms tick
  interrupts a different instruction, and loops that wait on the display
  run a different number of times.

So a kernel change is reviewed by its displays and file systems, which must
be unchanged except where the change means them to be; the counts may move.

## Space

The core must end by `0x1000` (`kernel.asm` asserts it); it now ends at
`0x0F80`, leaving 128 bytes. The system area must end by `0x6000`
(`APP_START`, the user-mode boundary of spec/isa.md §12); it ends at
`0x5FEF`, leaving 17 bytes. It fits because the editors, the assembler,
six file utilities and the shell's help text became programs in `/bin`,
and because the `CALL` macro's use of `CAL` (5 bytes instead of 9 or 11)
took a quarter off both the OS and the core. Moving `sys_script` and the
monitor's help text out of the core made room there too. A change to the core before `u_chkbuf`
moves it: update `chkbufAddr` in `lean/Gp8/Chkbuf.lean` (`make test` says
so).

Because the tables are aligned to 16 bytes, the code before them can grow by
up to 15 bytes without moving `kernel_end`, and a single byte more can move
it by 16. Assembling the core alone (stop the source at `kernel_end` with
`.end`) shows exactly where it ends.

Every buffer check, in the core and in the OS, goes through `u_chkbuf`, so
the rule of spec/kernel.md §3.1 is implemented once. Its machine code is
proved correct in `lean/Gp8/Chkbuf.lean`, which holds a copy of its bytes and
its address; `make test` fails if the kernel's `u_chkbuf` differs from that
copy. A change to `u_chkbuf`, or one that moves it, needs the copy updated
and the proof rebuilt (`make lean`). The same holds for the kernel entry
`u_entry` at `0x0080` and `lean/Gp8/Entry.lean` (`entryCode`); its targets
(`uFault`, `uSethook`, `uBadcall`, `uRte`) are addresses in the proof, so a
change that moves them needs them updated too. Likewise `u_start`
(`lean/Gp8/Ustart.lean`, `ustartCode`), the interrupt vector and `irq`
(`lean/Gp8/Tick.lean`, `vectorCode` and `irqCode`), and `u_fault` up to its
jump to `irq_hookret` (`lean/Gp8/Hook.lean`, `ufaultCode`).

The file system's write order is modelled in `lean/Gp8/Fs/Ops.lean`
(`createOps`, `replaceOps`, `deleteOps`, `renameOps`, and `compactOps` in
`Fs/Compact.lean`), transcribed from `fs.asm` and `fscalls.asm` by hand. A
change to the order in which the kernel programs or erases flash needs the
model, and its proofs, changed with it. `make test` compares the kernel's
writes with the model's on five operations (`lean/Gp8/Fs/Trace.lean`).
