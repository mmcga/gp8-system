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

Without a formatted file system the shell starts, but commands that need
files have nothing to work on. A tool that builds a flash image with a file
system and programs is not in the repository yet.

## Sources

`kernel.asm` is the top-level file: the protected core, then the resident OS
it includes.

| File | Contents |
|---|---|
| `kernel.asm` | Boot, system calls, the buffer check `u_chkbuf`, tick handler, monitor and HEX loader (the core, `0x0000`–`0x0FFF`) |
| `kernel.inc` | The interface for programs: addresses, ABI cells, macros, error and key codes |
| `fscalls.asm` | File-system and process system calls |
| `fs.asm` | GPFS: the on-flash format, directories, allocation and recovery |
| `console.asm` | Console output, scrolling, the screen copy and `k_edline` |
| `shell.asm` | The shell |
| `view.asm` | The viewer and disassembly display |
| `inspect.asm` | The catalog of installed components |
| `edit.asm` | The text editor and shared file primitives |
| `hexedit.asm` | The binary editor |
| `as.asm` | The native assembler |
| `as_tables.inc`, `dis_tables.inc` | Opcode tables for the native assembler and disassembler |
| `../lib/media.inc` | Video, audio and timer register names |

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

A change can also shift the boot's instruction count by a few instructions
without changing what the boot does: when a message string moves across a
256-byte page, printing it takes one more or one fewer step of its 16-bit
pointer increment.

## The core is full

The core must end by `0x1000` (`kernel.asm` asserts it), and it now ends
there exactly. The only slack is the alignment gap before its tables, 2
bytes. A change that adds to the core must first make room, for example by
moving code that the monitor does not need into the system area.

Because the tables are aligned to 16 bytes, the code before them can grow by
up to 15 bytes without moving `kernel_end`, and a single byte more can move
it by 16. Assembling the core alone (stop the source at `kernel_end` with
`.end`) shows exactly where it ends.

Every buffer check, in the core and in the OS, goes through `u_chkbuf`, so
the rule of spec/kernel.md §3.1 is implemented once.
