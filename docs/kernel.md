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
| `kernel.asm` | Boot, system calls, tick handler, monitor and HEX loader (the core, `0x0000`–`0x0FFF`) |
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

The image is 45,004 bytes, `0x0000`–`0xAFCB`. At import it was byte-for-byte
identical to the image of the original toolchain, which is what
`tests/golden/kernel.bin` records. Changing the kernel changes that image, so
a kernel change regenerates the goldens (`bin/run_tests --record`) after the
new image and boot output have been reviewed. Each fix comes with a test that
fails before it and passes after.
