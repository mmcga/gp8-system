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
a fault and the waiting-for-input exit status. `busy` checks that power-on
leaves the display controller idle with `--random-ram` too, by how many
`OUT`s complete before the output queue fills. `user` is a small kernel that
starts 34 misbehaving programs in user mode, one after another, and prints
`CAUSE`, `EPC`, `FADDR`, the program's X and `USP` at each entry to
`0x0080`: jumps and operand fetches below `0x6000`, every kernel-only
instruction, `SCM` and `LPM` outside the map, the private ABI cells, the
kernel's banks and the tick registers, both stack faults, `CAL` within
the program, into the kernel's code and with the stack full, a `RET` to
the address the kernel pushed, `SYS`, and a tick that returns to user mode.
`kstack` shows that an interrupt with the kernel stack full stops the
machine even in user mode. `call` shows `CAL` in kernel mode at the edge
of a full stack: it pushes the return address, low byte on top, with 8189
bytes on the stack, and faults F02 with 8191.

**Kernel.** `bin/kernel.bin` must equal `tests/golden/kernel.bin` byte for
byte. The runner then boots it in the simulator, types `mon` and `i` to enter
the monitor and show its status, and compares the display, final state and
exit status with the recorded output.

**Kernel programs.** Each `tests/kernel/NAME.asm` includes `kernel.inc` and
the built `bin/kernel.bin`, and puts a program in the application area at
`0x6000`. The runner assembles it (with `-I kernel -I .`), boots the image,
types the input listed for the case (for example `mon`, `r` and a line to
read), and compares the display, final state and exit status with the
recorded output. A kernel fix adds a program here that fails before the fix
and passes after it.

**Flash images.** Each image case builds a 512KiB image with `gp8fs image`
from the programs in `tests/image` and data files that the runner writes
into `tests/tmp` (text, `0xFF` bytes, files of exactly one sector and one
byte more, and files that fill the disk or overflow it). The cases that run
the system's programs (`edit`, `cp`, `write`, ...) add them with `--system`;
the files that fill the disk or the file table are sized for that. It
compares:
- the build's output and exit status (`NAME.build`), including the error
  cases: a full disk, a name too long, a program outside the application
  area;
- the `gp8fs tree` listing with a checksum of the file-system area, pages
  1–6, and `gp8fs check`'s report (`NAME.tree`), which pins every byte the
  builder wrote;
- for the cases that boot: the display after typing the case's commands
  (`NAME.boot`), and the listing, checksum and check of the flash the
  simulator saved (`NAME.after`), which pins what the kernel wrote; the
  check verifies, independently of the kernel, every checksum it wrote.

Some cases go further:
- **Readback.** A case can require a file the kernel wrote, read back with
  `gp8fs cat`, to equal a host file byte for byte (`cp` in `files`, the
  editor's save in `edit_save`), or another file of the same image as
  `gp8fs` built it (`native_asm`: the GP-8's own assembler against the host
  assembler).
- **Damaged flash.** A case can change bytes of the image before booting it
  (`gp8fs poke`): a program whose sector chain is broken or loops, a file
  whose chain loops, two directories that are each other's parent.
- **RESET.** A case can press RESET as soon as a given number of flash
  bytes has been programmed (`gp8 --reset-after-writes`), to see what an
  interrupted update leaves and how the kernel copes: a file's new sector
  linked but empty (`fgets_reset`), a file-table compaction
  (`compact_reset_*`), an editor save (`edit_reset_*`). The points come
  from sweeps over every flash write of the operation, which all agreed.
- **Every system call.** `calls` checks BANK, SEL, PAGE and the stack depth
  after every system call that returns.
- **User mode.** Every program runs in user mode. `faults_a` and `faults_b`
  run programs that write a private ABI cell, call into the kernel's code,
  make a `SYS` with no such call and overflow their stack: each ends with
  the OS's fault report, and the shell carries on. `hook` sets a tick hook
  with `k_sethook` that makes system calls itself. `huge` runs a program
  that fills the application area. `native_call` assembles a program on the
  GP-8 whose `CALL`s to the kernel and `PRINT` become `SYS`. Among the
  kernel programs, `hook_sel` sets its hook with `k_sethook` from the
  monitor, and `mon_oscall` shows that a program the monitor started cannot
  make the OS's calls.
- **Damage.** Mounting names damaged and lost files, and erases no data
  sector while there is damage. `cross_link_a` links one file's sector
  into another's: the boot names it, and deleting it frees nothing.
  `cross_link_b` deletes it, mounts again (`mon`, `o`), and shows the first
  write reclaiming its sector while the other file stays whole (read back).
  `lost` gives a file a directory that does not exist. `nofs` has no
  file system at all: every file command fails with "no file system", and
  the shell carries on.
- **Checksums.** `checksum` changes a byte in a file and one in a program:
  `cat` and `cp` say "corrupted file" and the program does not run.
  `unsealed` changes a byte in a sector without the seal, which is read as
  it is. `bigcount` corrupts two sectors' counts past 3580: the unsealed
  one reads as 3580 bytes and no further, the sealed one as corrupted. The RESET cases cover the seal's writes: a sweep of every write of
  `write` and of an editor save found every file readable at every point.
- **Block reads and writes.** `block` reads a file with `f_read` in blocks
  across its end, makes the calls `f_read` and `f_write` reject, and writes
  a file with one `f_write`; `cp` copies with them, so `files` (read back),
  `full` and `chain_loop` cover them too. `chain_loop`,
  `exec_badlink` and `exec_loop` show the damaged program or file named at
  boot.

**Proved code.** `lean/Gp8/Chkbuf.lean`, `Entry.lean`, `Ustart.lean`,
`Tick.lean`, `Hook.lean` and `FlashCalls.lean` prove properties of
`u_chkbuf`, `u_entry`, `u_start`, the interrupt vector, `irq`, `u_fault`,
the short calls `k_fwrite`, `k_ferase`, `k_fread`, `k_version`,
`k_kbhit` and `k_getc` (their slots and bodies), and `k_putc`'s path
through the console (`sys_putc`, `i_cout`, `OS_CONPUT`, `con_put` to
`con_sync`, `scr_addr` and `scr_put`, `con_newline` to the end of
`con_escape`, and `scr_get` to the end of `scr_clear`) from copies of their
bytes. The runner checks
each copy, and the address it starts at, against `bin/kernel.bin` and
`bin/kernel.lst` (`run_proof_code_check`), and that it ends where its
docstring says: in whole instructions, the last of them at an address the
runner records (`u_chkbuf`'s last `RET`, the `RTE`s of `u_rte` and
`u_start`, the vector's jump to `irq`, `irq`'s last `RTI`, `u_fault`'s
jump to `irq_hookret`, each slot's jump and each flash call's last
`RET`). docs/proofs.md describes the
proofs.

**The Lean model against the simulator.** When `bin/gp8lean` is built
(`make lean`), the runner runs every simulator case but those with
`--random-ram` (the model's RAM starts zeroed), the kernel's boot and
every kernel program case on both `bin/gp8` and `bin/gp8lean`, with the
same arguments and `--trace`, and checks they print the same trace and
final state, apart from the display box and line endings
(`run_lean_cases`). Without it the runner says SKIP.

**The file system's order of writes.** `lean/Gp8/Fs/Trace.lean` records,
for five operations (a file replaced, a new file of one sector and one of
two, a delete, a rename), the flash writes the crash model makes, as lines,
and proves the model makes them. The runner boots a system image, types
the operation, logs the kernel's flash writes (`gp8 --flash-log`), names
each the way Trace.lean describes, and checks they are those lines
(`run_trace_case`). The lines name each write's kind, slot or sector, link
and count, not the id, name or data written. A change to the order in which the kernel writes, or
to where it allocates, shows up here: update the lines, and the model if
the order changed.

The images were checked byte for byte against the original toolchain's
image builder when `gp8fs` was written.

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
