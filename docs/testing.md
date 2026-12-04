# GP-8 tests

Run the whole suite from the repository root:

```
make test
```

The only tool needed is a C compiler (and `make`). The suite drives the
`gp8asm`, `gp8dis`, `gp8` and `gp8fs` programs that `make` builds in
`bin/`, and the kernel image `bin/kernel.bin`, as separate processes, so no
test framework or scripting language is required.

## Layout

| Path | What it is |
|---|---|
| `tests/run_tests.c` | The test runner (built as `bin/run_tests`). |
| `tests/golden/*.asm` | Assembler inputs. |
| `tests/golden/support/` | Include, import and `-I` fixtures, plus a binary for `.incbin`. |
| `tests/golden/*.bin`, `*.lst`, `*.hex`, `*.stdout`, `*.stderr`, `*.exit` | Recorded output of the current build. |
| `tests/sim/*.asm` | Simulator programs. |
| `tests/sim/*.stdout`, `*.stderr`, `*.exit` | Recorded simulator output. |
| `tests/golden/kernel.bin` | The kernel image. |
| `tests/golden/kernel.stdout`, `.stderr`, `.exit` | Recorded kernel boot into the monitor. |
| `tests/kernel/*.asm` | Programs that run on the kernel. |
| `tests/kernel/*.stdout`, `*.stderr`, `*.exit` | Their recorded output. |
| `tests/image/*.asm` | Programs put into flash images. |
| `tests/image/*.build`, `*.tree`, `*.boot`, `*.after` | Recorded image builds, listings and boots. |
| `tests/tmp/` | Per-run output (ignored by git). |

## What is checked

**Golden output.** For each assembler case, the runner assembles
`tests/golden/NAME.asm` with `-o`, `-l` and `--hex` and compares the binary, listing,
HEX file, standard output, standard error and exit status with the recorded
files. Error and warning cases must also produce no output files. Test names
that share a source (`funcs_nostrip`, `full`) record their own products.

**Disassembler round trip.** Every successful case that asks for it is
disassembled from both the raw `.bin` and the Intel `.hex`, reassembled with
`--no-prelude`, and the bytes must match the original. This covers `.org`
gaps, `.fill`, invalid opcodes and the `.skipcheck off` header.

**Simulator.** Each `tests/sim/NAME.asm` is assembled with `--no-prelude` and run;
the display, final state and exit status must match the recorded output.
Cases cover arithmetic, display and console output, queued input, `--trace`,
a fault and the waiting-for-input exit status.

**Kernel.** `bin/kernel.bin` must equal `tests/golden/kernel.bin` byte for
byte. The runner then boots it in the simulator, types `mon` and `i` to enter
the monitor and show its status, and compares the display, final state and
exit status with the recorded output.

**Kernel programs.** Each `tests/kernel/NAME.asm` includes `kernel.inc` and
the built `bin/kernel.bin`, and puts a program in the application area at
`0xB000`. The runner assembles it (with `-I kernel -I .`), boots the image,
types the input listed for the case (for example `mon`, `r` and a line to
read), and compares the display, final state and exit status with the
recorded output. A kernel fix adds a program here that fails before the fix
and passes after it.

**Flash images.** Each image case builds a 512KiB image with `gp8fs image`
from the programs in `tests/image` and data files that the runner writes
into `tests/tmp` (text, `0xFF` bytes, files of exactly one sector and one
byte more, and files that fill the disk or overflow it). It compares:
- the build's output and exit status (`NAME.build`), including the error
  cases: a full disk, a name too long, a program outside the application
  area;
- the `gp8fs tree` listing with a checksum of the file-system area, pages
  1–6 (`NAME.tree`), which pins every byte the builder wrote;
- for the cases that boot: the display after typing the case's commands
  (`NAME.boot`), and the listing and checksum of the flash the simulator
  saved (`NAME.after`), which pins what the kernel wrote.

The `files` case also has the kernel copy a file with `cp` and requires the
copy, read back with `gp8fs cat`, to equal the original byte for byte. The
`fgets_reset` case presses RESET while `cp` writes a file
(`--reset-after-writes`), at the moment a new sector has been linked to it
but not yet written, and then reads the repaired file. The images were
checked byte for byte against the original toolchain's image
builder when `gp8fs` was written.

Text products are recorded with LF line endings. The tools write listings,
HEX files and messages in text mode, so the runner turns CR LF into LF before
comparing; the binary is compared byte for byte.

## Recording

The assembler and simulator goldens were recorded from the build before the
assembler modules were split (the later `quirks` case was checked against
that build separately). For those tools an output change is a bug, not a
test update. The kernel goldens change whenever the kernel is changed on
purpose, and so do the image boots, whose displays and instruction counts
come from the kernel. When an output change is intended, regenerate the
goldens with:

```
bin/run_tests --record
```

then run `bin/run_tests` to confirm a normal pass, and review the changed
golden files. Do not use `--record` to hide a mismatch.
