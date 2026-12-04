# GP8K Kernel Interface

This document specifies GP8K, the resident kernel and operating system of
the GP-8. It covers the flash and RAM layout, the boot sequence, the system
calls applications use, and the monitor. The machine it runs on is specified
in [isa.md](isa.md); the assembler that builds it in [asm.md](asm.md). The
sources are in [`kernel/`](../kernel); `kernel/kernel.inc` defines every
constant named here, for programs to include.

## 1. Layout

### 1.1 Code RAM and flash

| Range | Contents |
|---|---|
| Page 0, `0x0000`–`0x0FFF` | The kernel core: boot, system calls, tick handler and monitor. This sector is protected (isa.md §3.1) |
| Page 0, `0x1000`–`0x5FFF` | The system area: the resident OS, shell and viewer |
| Page 0, `0x6000`–`0xFFFF` | The application area, 40KiB: the program that runs |
| Pages 1–6 | GPFS, the file system: 94 sectors of 4KiB |
| Page 7 | Raw data for applications (`k_fwrite`, `k_ferase`) |

Writing flash needs the front-panel WRITE switch on. With it off, `SPM` and
`SER` fault the CPU (F03, isa.md §6.6), and software cannot read the switch
beforehand. So a file write, `k_fwrite`, `k_ferase`, or the monitor's `e` or
`l` freezes the machine until RESET when the switch is off. Nothing else
writes flash: booting, reading files and `k_exec`, which loads a program into
the code RAM with `SCM`, all work with the switch off.

### 1.2 Scratch RAM

| Bank | Owner |
|---|---|
| 0 | Application (the default window) |
| 1 | Alias of the common area (isa.md §3.3); not for buffers |
| 2–55 | Applications. Bank 2 is reserved by `kernel.inc` |
| 56 | Viewer state and line-editor history |
| 57 | Console state and line editor |
| 58–59 | Console screen copy, four rows per bank |
| 60 | File handles, sector map and program arguments |
| 61 | Shell |
| 62 | File system state and path buffer |
| 63 | Kernel core |
| 64–71 | Framebuffer |
| 127 | Media registers |
| 128–254 | Applications (extended RAM) |
| 255 | Script state and the tick cells |

Banks 56–63 and 255 are the *kernel banks*.

### 1.3 ABI cells

Common addresses `0x70`–`0x7F` hold the system-call interface. `kernel.inc`
reserves them so that `.var` and `.cvar` never allocate them.

| Address | Name | Use |
|---|---|---|
| `0x70` | `K_A` | Byte argument or result; error code |
| `0x71` | `K_B` | Second byte argument or result |
| `0x72`–`0x73` | `K_P` | Pointer argument, little-endian |
| `0x74`–`0x75` | `K_N` | Number or second pointer, little-endian |
| `0x76` | `K_SAVBANK` | Caller's bank during a call (kernel private) |
| `0x77` | `K_CON` | 1 while the OS runs (kernel private) |
| `0x78` | `K_RET` | Reserved (kernel private) |
| `0x79` | `K_RUN` | 1 while an application runs (kernel private) |
| `0x7A`–`0x7B` | `K_MAGIC` | `0xA5 0x5A` once initialized (kernel private) |
| `0x7C` | `K_EXITCODE` | Exit code of the last application |
| `0x7D`–`0x7E` | `K_T0`, `K_T1` | Kernel scratch |
| `0x7F` | `K_LAST` | Last byte printed through a system call |

## 2. Boot

Reset starts at `0x0000`, which jumps to the boot code:

1. Select bank 63 and PAGE 0, and empty the stack.
2. Compare `K_MAGIC` with `0xA5 0x5A`. A mismatch is a *cold boot*; a match
   is a *warm reset*, since RAM survives reset (isa.md §11).
3. Cold boot: initialize the ABI cells, empty the input queue, zero the tick
   counters, and arrange for the script `/autoexec` to run.
4. Warm reset: stop any running script and count the reset. If `K_RUN` is
   set, the reset interrupted an application: clear `K_RUN` and set
   `K_EXITCODE` to `0xFF`. If the input queue is not empty, take its first
   byte; if that is ESC, enter the monitor. (A byte other than ESC is lost:
   the CPU cannot look at queued input without taking it.)
5. Clear the application tick hook, set the tick period to 10ms and enable
   interrupts.
6. If the system area begins with the signature `GPOS` (`OS_MAGIC`,
   `0x1000`), jump to `OS_BOOT` (`0x1004`) with the boot reason in `K_A`;
   otherwise start the monitor.

| Boot reason | Meaning |
|---|---|
| 0 | Cold boot |
| 1 | Warm reset |
| 2 | Reset interrupted an application |
| 3 | Returned from the monitor (`o`) |

## 3. System calls

### 3.1 Conventions

Programs run in user mode (isa.md §12) and enter the kernel only with
`SYS n`, where `n` is the call's address divided by 8, plus `0x40` for the
OS calls: `k_exit` is `SYS 2`, `k_version` `SYS 15`, `f_open` `SYS 0x42`,
`k_uptime` `SYS 0x55`. `k_sethook` is `SYS 1`. `kernel.inc`'s `KCALL name`
assembles the right `SYS`, and its macros use it. The kernel's own code calls
the addresses. The OS calls can be made only while the OS runs: in a program
the monitor started they do not exist. A `SYS` with a number that is no call
ends the program (§3.6). Arguments and results pass through the ABI cells.
Unless a call says otherwise, it:
- returns its status in X and `K_A` (`E_OK` = 0);
- preserves the caller's BANK and SEL;
- returns with PAGE 0.

Strings and buffers are in the caller's bank. A buffer that a call writes
is *rejected* when:
- it wraps past `0xFF`;
- it starts in the common area (below `0x80`) and reaches the ABI cells
  (ends above `0x6F`);
- it lies in bank 1's window, which shows the common area, and ends above
  `0xEF`;
- it lies in the window of any other bank except 0, 2–55, 128–254, and the
  shell's bank 61 for the OS's own calls (while no program runs:
  `K_RUN` = 0). That rules out the kernel banks, the framebuffer and the
  media registers.

The calls that read the caller's RAM above `0x7F` (the file-system calls,
for paths, `f_write`, `f_puts` and `k_exec`'s arguments; `k_script`) refuse
a program's call made with BANK set to a kernel bank (56–63 or 255) with
`E_RANGE`, and read nothing: a program cannot read those banks itself, and
a call does not read them for it.

A call that rejects a buffer returns `E_RANGE`, except the calls that return
a length: `k_readln` and `k_edline` return length 0 with `K_B` = 0,
`f_read` and `f_gets` return length 0 with `K_B` = `E_RANGE` (their
status), and `k_getargs` returns length 0. All system calls apply the same rule, in the
monitor as in the OS.

### 3.2 Core calls (`0x0010 + 8n`)

| Address | Name | Arguments → results |
|---|---|---|
| `0x0010` | `k_exit` | `K_A` = exit code. Does not return |
| `0x0018` | `k_putc` | Print `K_A` |
| `0x0020` | `k_getc` | Wait for input → X = `K_A` = byte |
| `0x0028` | `k_kbhit` | → X = `K_A` = 1 if input is waiting |
| `0x0030` | `k_puts` | Print the NUL-terminated page-0 string at `K_P` |
| `0x0038` | `k_putsi` | Print the NUL-terminated string that follows the `SYS` (in the kernel, the `CALL`); the program continues after its NUL |
| `0x0040` | `k_puthex` | Print `K_A` as two hex digits |
| `0x0048` | `k_putdec` | Print `K_A` in decimal |
| `0x0050` | `k_putdec16` | Print `K_N` in decimal; `K_N` kept |
| `0x0058` | `k_readln` | Read a line into `K_P`, at most `K_B` characters (at most 47: a larger `K_B` reads 47) → X = length, `K_B` = CR; a rejected buffer gives length 0 and `K_B` = 0 |
| `0x0060` | `k_fread` | → X = `K_A` = flash byte at page `K_B`, address `K_P`. Page above 7: X = 0, `K_B` = `0xFF` |
| `0x0068` | `k_fwrite` | Program `K_A` at page 7, address `K_P` (`K_B` = 7). Flash can only clear bits: erase first. `E_RANGE` if `K_B` is not 7; `E_IO` if the byte does not read back |
| `0x0070` | `k_ferase` | Erase the 4KiB sector at page 7, address `K_P` (`K_B` = 7). `E_RANGE` if `K_B` is not 7 |
| `0x0078` | `k_version` | → X = `K_A` = `0x21`, `K_P` = address of the name `GP8K`, which the program can print with `k_puts` |
| (`SYS 1`) | `k_sethook` | `K_P` = a routine to run on the tick (§3.5); 0 = none → X = `K_A` = 0 |

### 3.3 OS calls (`0x1010 + 8n`)

Paths are NUL-terminated strings of at most 39 characters; names have at most
12. At most four files are open at once, with handles 0–3.

| Address | Name | Arguments → results |
|---|---|---|
| `0x1010` | `f_open` | `K_P` = path, `K_A` = mode (0 read, 1 write) → `K_B` = handle. Writing an existing file writes new contents that replace the old ones when the handle is closed; until then the file keeps its old contents, and it cannot be opened again (`E_BUSY`) |
| `0x1018` | `f_close` | `K_A` = handle. Closing a file opened to replace it puts the new contents in place; `E_NOSPC` if the file table has no room for that, and the file keeps its old contents |
| `0x1020` | `f_getc` | `K_A` = handle → X = `K_A` = byte, `K_B` = status (0, `E_EOF` or an error) |
| `0x1028` | `f_putc` | `K_A` = handle, `K_B` = byte. A write that finds the disk full returns `E_NOSPC`. For a file opened to replace an existing one, the new contents are then dropped and the handle closed (a later `f_close` returns `E_BADF`): the file keeps its old contents. A new file stays open with what was written. The same holds for `f_puts` and `f_write` |
| `0x1030` | `f_gets` | `K_A` = handle, `K_P` = buffer, `K_B` = maximum → X = `K_A` = length, `K_B` = status (`E_EOF` only when nothing was read). A line ends at LF, CR is dropped, NUL is added; the rest of a long line is skipped, with `K_N` = 1 |
| `0x1038` | `f_delete` | `K_P` = path of a file or an empty directory |
| `0x1040` | `f_rename` | `K_P` = old path, `K_N` = new path (renames or moves). A directory cannot move into itself or below itself: `E_INVAL`. The check follows the new directory's parents for at most 254 steps, and a longer chain, which only a damaged table holds (it has 127 entries), gives `E_INVAL` too |
| `0x1048` | `f_mkdir` | `K_P` = path |
| `0x1050` | `f_readdir` | `K_P` = directory, `K_A` = cursor (0 = first), `K_N` = info buffer → `K_B` = next cursor; `E_EOF` at the end |
| `0x1058` | `f_stat` | `K_P` = path, `K_N` = info buffer |
| `0x1060` | `f_chdir` | `K_P` = path |
| `0x1068` | `f_getcwd` | `K_P` = buffer, `K_B` = size. A path that does not fit, with its NUL, gives `E_RANGE`. The call follows at most 255 directories up from the current one; a longer chain, which only a damaged table holds, has a path longer than any buffer, and gives `E_RANGE` |
| `0x1070` | `f_free` | → `K_N` = free sectors, `K_B` = free file-table entries |
| `0x1078` | `k_getargs` | `K_P` = buffer, `K_B` = size → X = `K_A` = length |
| `0x1080` | `k_exec` | `K_P` = program path, `K_N` = argument string (0 = none). Does not return on success. A program whose sector chain does not end properly (a bad link, a free sector, a loop) is not run: `E_IO` |
| `0x1088` | `f_puts` | `K_A` = handle, `K_P` = NUL-terminated string |
| `0x1090` | `f_seek` | `K_A` = handle open for reading, position = `K_B ‖ K_N` (24 bits). Past the end: at the end |
| `0x1098` | `k_edline` | Edit a line on the current row. `K_P` = buffer, `K_B` = maximum (at most 47), `K_A` bit 0 = no new line after, bit 1 = start with the buffer's text → X = `K_A` = length, `K_B` = CR or ESC; a rejected buffer gives length 0 and `K_B` = 0. The cursor shows while editing and is left as the caller had set it (`ESC C`) |
| `0x10A0` | `k_script` | `K_P` = path of a script; the shell runs one line before each prompt. A key typed before a line starts stops the script, and that key is dropped; keys typed while the last line runs are kept for the shell. A line over 47 characters is not run: the shell prints "script line too long" and stops the script |
| `0x10A8` | `k_uptime` | → X = `K_A` = hundredths of a second, `K_N` = seconds bits 15–0, `K_P` = seconds bits 31–16 |
| `0x10B0` | `f_read` | `K_A` = handle, `K_P` = buffer, `K_B` = maximum (1–255) → X = `K_A` = bytes read, `K_B` = status (`E_EOF` only when nothing was read; `E_IO` where a chain breaks, after the bytes before it). A buffer is rejected as for any call that writes (§3.1), with length 0 and `K_B` = `E_RANGE`; `K_B` = 0 is rejected too |
| `0x10B8` | `f_write` | `K_A` = handle, `K_P` = buffer, `K_B` = count (0–255) → X = `K_A` = status, `K_B` = bytes written: all of them, or fewer with `E_NOSPC` |

`f_readdir` and `f_stat` fill a 17-byte info buffer: the NUL-terminated name
at offset 0, the size (24 bits, little-endian) at offset 13, and the type at
offset 16 (1 file, 2 directory).

**Line ends.** `k_edline` ends a line at CR or at LF, and returns `K_B` = CR
for either. When a line ended with CR, an LF that comes next is skipped as
the rest of that line end, so lines ended by CR LF, as a serial or USB link
may send them, read as one line each. Under the OS, `k_readln` runs
`k_edline` (with `K_A` = 0), so the same holds for it. The monitor reads its
commands with the core's own line reader, and so does `k_readln` in a
program the monitor started (`r`): there a line ends at CR or at LF, and the
LF of a CR LF reads as a second, empty line. The monitor ignores an empty
command.

**Editing keys.** `k_edline` inserts every byte from `0x20` up at the
cursor, and ignores other control bytes except its keys: BS erases the
character before the cursor, `0x7F` (`KEY_DEL`) the one at the cursor,
the arrows, Home and End (`KEY_*` in `kernel.inc`) move, Up recalls the
last line entered, Down and ESC clear the line (ESC ends a field, `K_A`
bit 0). The core's line reader keeps only `0x20`–`0x7E`, and treats `0x7F`
as BS: it erases the last character.

### 3.4 Error codes

| Code | Name | Meaning |
|---|---|---|
| 0 | `E_OK` | Success |
| 1 | `E_EOF` | End of file, or no more entries |
| 2 | `E_NOENT` | No such file or directory |
| 3 | `E_EXIST` | Already exists |
| 4 | `E_NOTDIR` | Not a directory |
| 5 | `E_ISDIR` | Is a directory |
| 6 | `E_NOTEMPTY` | Directory not empty |
| 7 | `E_NOSPC` | Flash or file table full |
| 8 | `E_NAME` | Bad name, or path too long |
| 9 | `E_BADF` | Bad file handle |
| 10 | `E_BUSY` | File open, or directory in use |
| 11 | `E_INVAL` | Invalid request |
| 12 | `E_MFILE` | Too many open files |
| 13 | `E_NOFS` | No file system |
| 14 | `E_NOEXEC` | Not an executable, or too large |
| 15 | `E_RANGE` | Buffer rejected (§3.1) |
| 16 | `E_IO` | Corrupted data (a broken sector chain) |

### 3.5 The tick

The kernel programs the tick interrupt (isa.md §8) for every 10ms. Its
handler, at `0x0008`, counts time in bank 255, which is the kernel's: a
program reads the time with `k_uptime`.

| Address | Name | Contents |
|---|---|---|
| `0xF8` | `K_TICKS` | Hundredths of a second, 0–99 |
| `0xF9`–`0xFC` | `K_SECS` | Seconds since the cold boot, 32 bits, little-endian |
| `0xFD`–`0xFE` | `K_HOOK` | An application's tick routine; high byte 0 = none |

An application can have a routine of its own run on the tick by passing
its address to `k_sethook`. The kernel removes the hook when the application
ends, when `k_exec` replaces it, and on reset, so a hook never outlives its
program. A hook:
- runs in user mode, on ticks that interrupt the program itself. A tick
  that comes while the kernel runs, in a system call or while a program
  waits in `k_getc`, does not run it: the next tick that finds the program
  running does. So a hook never interrupts a system call, and it may make
  system calls of its own;
- is called like a subroutine (it ends with `RET`), with BANK 0, SEL 0,
  PAGE 0 and interrupts disabled. A, B, SEL, BANK and PAGE are restored
  after it; anything else it changes (common RAM, other banks, the media
  registers) it saves and restores itself. The ABI cells are the program's,
  so a hook that makes system calls must leave them as it found them if the
  program uses them;
- must finish well within 10ms; ticks that arrive while it runs merge into
  one;
- runs on the program's stack: the handler pushes 2 bytes on it, the gate
  its `RET` returns to, and the hook's own use comes on top. When the
  program's stack holds 7936 bytes or more, the hook is not run;
- ends the program like any other code if it faults (§3.6).

### 3.6 Programs and faults

The OS's `k_exec` and the monitor's `r` start a program in user mode, with
the kernel's stack empty, BANK 0, PAGE 0, SEL 0, A and B the high and low
bytes of its start, and its own stack holding only the address `0x0000`.
The program reaches the kernel only through `SYS` and its faults, and the
CPU keeps it away from the kernel's code, RAM banks, private ABI cells, the
file system's flash and the tick (isa.md §12.2). It ends:
- with `k_exit`: the exit code is `K_A`;
- with `RET` from its top level, which returns to `0x0000`: the fetch there
  faults, and the kernel ends the program with X as its exit code;
- with a fault, `Fn` (isa.md §7), or a `SYS` with no such call, which counts
  as `F00`: the exit code is `0xF0 + n`.

Either way the kernel closes its files and removes its hook. After a fault
the OS reports it, with the instruction's address and the address the
failed check concerned (for a bad `SYS`, the call's number):

```
APPLICATION FAULT F06 write
PC 6019  ADDR 0076
```

The names are `call`, `pop`, `push`, `flash`, `opcode`, `state`, `write`,
`read`, `fetch` and `kernel` (a kernel-only instruction). The monitor prints
the exit code, as for any program that ends with one.

## 4. The resident OS

The system area holds the services behind the OS calls and the programs that
run without loading the application area:

- **console:** a 32×8 copy of the display that system-call output keeps up to
  date, with scrolling and `k_edline`. Programs that write with `OUT` bypass
  it; the shell redraws the screen after they end;
- **GPFS:** the file system on pages 1–6 (§6). Each file is a chain of 4KiB
  sectors, written from the start. A RESET never leaves a file that was
  being rewritten partly old and partly new, or empty: its new contents
  replace the old ones only when the file is closed (§3.3, `f_open`);
- **the shell,** which finds programs in the current directory, then in
  `/bin`. Its own commands are `ls`, `cd`, `pwd`, `mkdir`, `rmdir`, `rm`,
  `cat`, `more`/`view`, `xd`, `dis`, `os`, `run`, `format`, `mon`, `cls`
  and `help`, which shows the text in `/bin/help.txt` as `cat` would;
- **the viewer,** behind `more`, `xd`, `dis` and the scrolling of long
  command output. `cat` and `help`, and the listings of `ls` and `pwd`,
  print in place what fits above the prompt; there, as in the
  viewer, a control byte or a byte from `0x7F` up shows as `.`, TAB as a
  space and CR not at all, so a file's bytes or a name cannot move the
  cursor, clear the screen or send an escape sequence.

**The console.** Output through the system calls takes the same bytes as
the display (isa.md §9.2), with these differences: text that goes below the
last row scrolls the screen up instead of clearing it; LF moves to the
start of the next row at once (scrolling at the bottom); BS clears a
pending wrap, or else moves back one column, and stops at column 0 instead
of going to the end of the row above; TAB moves to the next multiple of 4
and past column 31 stays on column 31 without a pending wrap, so the next
character overwrites that column. Escape sequences (`ESC Y`, `K`, `D`,
`C`) go to the display as they are, and the console follows them.

**The system's programs.** These are ordinary programs in `/bin`, built
from `progs/` (`gp8fs image --system` installs them). They use only system
calls, so a disk without them still boots and runs the shell:

| Program | Use |
|---|---|
| `edit f` | The text editor |
| `hexedit f` | The binary editor (the same program as `edit`, started in its binary mode) |
| `asm src [out]` | The native assembler |
| `cp [-f] a b` | Copy a file; `b` may be a directory; `-f` replaces an existing file |
| `mv a b` | Rename or move a file or directory |
| `touch f` | Make an empty file, unless `f` exists |
| `df` | Free space and free file-table entries |
| `write f` | Type lines into `f`; a line `.` ends |
| `recv f` | Receive raw text into `f` until ESC; CR and CR LF become LF |

They report errors with the shell's messages, and end with the error as
their exit code. The editors save a file through a copy: they write
`/.edit.tmp` whole, then delete the file and rename the copy to its name.
A full disk or a RESET while the copy is written leaves the file as it
was; a RESET between the delete and the rename leaves the new text in
`/.edit.tmp`, and the next save asks for it to be checked first. Saving
therefore needs room for a second copy of the file.

**Loading programs.** `k_exec` copies a program from its file into the code
RAM at its load address and runs it. It records which file-table entry it
copied (the table's generation byte and the entry's slot) in two bytes of
the code RAM, and when it runs that same entry again it skips the copy:
running a program again is quick. The record is cleared at power-on (the
code RAM is reloaded from the flash), whenever the monitor starts (it may
load code), and by `format`; copying another program replaces it. A file
that changes gets a new entry, since entries are never rewritten, so a
changed program is always copied. So:
- a program that changes its own code (`SCM`) finds those changes when it
  runs again, unless the monitor or another program ran in between;
- the code RAM past the end of a program keeps whatever was there;
- the generation byte wraps after 256 compactions of the file table, so a
  different program that lands in the same slot after a multiple of 256
  compactions would not be copied. In practice this needs tens of
  thousands of file writes between two runs.

## 5. The monitor

The monitor is a recovery console in the protected core. It writes straight
to the display, without the OS console. It starts when:
- the shell command `mon` is given;
- ESC is waiting during a warm reset;
- the system area has no `GPOS` signature at boot.

| Command | Operation |
|---|---|
| `h` | Print help |
| `i` | Print the version, reset count, application status and last exit code |
| `r [addr]` | Run code RAM at `addr` in user mode (default `0x6000`; at least `0x6000`) |
| `l` | Load Intel HEX from the input |
| `d [addr]` | Dump 12 bytes of flash, in rows of 4; the dump stops at the end of page 7 |
| `e addr` | Erase the 4KiB flash sector at `addr` |
| `o` | Return to the OS |

`r` and `o` print "not installed" when there is no program at the address
or no OS in the system area, and so does `h` when there is no OS: the help
text belongs to the OS, a NUL-terminated string at `OS_HELP` (`0x11C8`).

The HEX loader accepts data records of up to 47 bytes and type 04 records
that select flash pages 0–7, with their 2 data bytes (`00 0p`); a type 04
record of another length is a bad page. Type 01 ends the load, and other
types are skipped. It erases each 4KiB sector the first time a
record touches it, then programs and verifies each byte. Page 0 below
`0x1000` is refused, so the core cannot be overwritten; the system area can
be rewritten to recover a damaged OS. A data record that runs past the end
of a 64KiB page continues at the start of the next page, as in Intel HEX,
and the records after it stay on that page until the next type 04 record;
past page 7 the bytes are refused.

After an error (a bad hex digit, a record over 47 bytes, a bad checksum, a
bad page, a protected address or a failed verify) the loader discards the
rest of the current line, waiting for it if it is still arriving, and then
everything queued. The line ends at the first byte below `0x10`, such as CR
or LF. The rest of a bad upload therefore never runs as monitor commands:
commands are case-insensitive, and hex digits include `d` and `e`, the dump
and erase commands. ESC aborts the load and discards what is queued.

## 6. The file system on flash

GPFS occupies sectors 16–111 of the flash (pages 1–6); sector `s` starts at
flash address `s × 0x1000`. Flash bits can only be cleared by programming
and set again by erasing a whole sector, so every byte is programmed at most
once between erases, and each structure below is written in an order that a
RESET at any point leaves repairable.

### 6.1 The file table

Sectors 16 and 17 each hold a file table. One is active; the other is the
target of a compaction. A table is 128 slots of 32 bytes:

| Slot | Contents |
|---|---|
| 0 | The header: `GPFS`, then a generation byte |
| 1–127 | Entries |

| Offset | Entry field |
|---|---|
| 0 | State: `0xFF` free, `0x55` live, `0x00` dead |
| 1 | Id, 1–254, kept for the life of the file or directory |
| 2 | Parent: the id of the directory it is in; 0 is the root |
| 3 | Type: 1 file, 2 directory |
| 4 | First data sector; `0xFF` for an empty file or a directory |
| 5–7 | Reserved, `0xFF` |
| 8–19 | Name: 1–12 bytes from `!` to `~` (`0x21`–`0x7E`), padded with NUL; no `/` |
| 20–31 | Reserved, `0xFF` |

The root has id 0 and no entry. Entries are appended in the first free slot,
and an entry is live once its state byte is programmed, last. A change that
cannot be made by clearing bits (a rename, a truncation) writes a new entry
and kills the old one. When the table is full, the live entries are copied
into the other table under a header with the next generation, and the old
table is erased. When both headers are valid at mount, a compaction was
interrupted: the table whose generation is one more than the other's is the
newer one.

When neither table has a header and every sector from 16 to 111 starts with
`0xFF` (erased), the flash is an empty file system, formatted on the first
write. Any other content gives `E_NOFS`.

### 6.2 Data sectors

Sectors 18–111 hold file data, 94 sectors in all. Each file is a chain of
sectors:

| Offset | Contents |
|---|---|
| 0 | `0x55`: allocated (`0xFF`: free, erased) |
| 1 | The next sector of the file; `0xFF` for the last |
| 2–3 | The number of data bytes, little-endian; `0xFFFF` while the sector is being written |
| 4–451 | Markers: bit `i % 8` of byte `4 + i / 8` is cleared when data byte `i` is `0xFF` |
| 452–453 (`0x1C4`–`0x1C5`) | The checksum, `a` and `b` (below) |
| 454 (`0x1C6`) | `0x55` once the checksum is written: the sector is *sealed* |
| 455–515 | Unused (`0xFF`) |
| 516–4095 | Data, up to 3580 bytes |

A sector whose count was never written (because of a RESET during a write)
is measured from its contents: its length runs to its last byte that is not
`0xFF` or to its last cleared marker, whichever is later. A data byte of
`0xFF` looks the same as unwritten flash, and the markers tell them apart.

**Checksums.** When a sector's count is written (the sector is full, its
file is closed, or a repair finalizes it), its checksum is written after
it, and the seal last. With `c` the count's low byte, `h` its high byte and
`d₀ … dₙ₋₁` its data: `a = c`, `b = h`, then for each byte in order
`a ← a + dᵢ`, `b ← b + a`, modulo 256. A sector is checked before the
first of its bytes is read (by `f_getc`, `f_gets`, `f_read`, after
`f_seek`, and by `k_exec` for every sector of a program before it copies
any): if the sums differ, the read stops there with `E_IO`, and `k_exec`
returns `E_IO` without running the program. A sector without the seal is
not checked: a RESET between the count and the seal leaves one, and so do
images written before checksums. A count above 3580 is damage: the kernel
reads and sums at most a sector's 3580 bytes (the count as stored still
seeds the sums), so a sealed sector with such a count fails its check and
an unsealed one reads as 3580 bytes, never past its end. Mounting does not check data: that would
read the whole flash.

### 6.3 Mounting, repair and damage

Mounting (at boot, and when the shell comes back from the monitor) reads the
flash but never writes it, so it works with the WRITE switch off. It finds
what a RESET in the middle of an update leaves: an entry superseded by its
new copy, a last sector without its count, an allocated sector that no file
reaches, a table left by a compaction. Reading works around them, and the
first operation that writes repairs them: it kills the superseded entry,
writes the count, erases the unreachable sectors and the older table.

Mounting sets aside at most four superseded entries. The kernel's updates
leave at most one: an update writes one new entry before it kills the old
one, and the first operation that writes after a mount repairs before it
changes anything. More can only be in a damaged or host-built table; the
ones past the fourth are not set aside, and where an entry is looked up by
its id, the first live one in the table counts.

Mounting also finds damage that no RESET leaves, and names it on the
console after the OS's first line:

```
*damaged: notes
*lost: old
```

- **Damaged:** a file whose chain links to a sector number outside 18–111
  or to a free sector, comes back to one of its own sectors, or runs into a
  sector of a file mounted before it. Reading it stops where the chain
  breaks, with `E_IO` (`cp` says "corrupted file" and keeps what it read).
- **Lost:** an entry whose directory does not exist. No path reaches it,
  but its sectors stay its own.

Nothing repairs damage. While there is any, no data sector is erased:
deleting or replacing a file removes its entry but leaves its sectors, and
the first write leaves the sectors no file reaches, since they may hold
the rest of a damaged file, and a shared sector belongs to two. Once the
damaged files are deleted, the next mount finds none, and the first write
after it erases what they left. Directories that are each other's parent
are not reported: their files are unreachable, but the file system works.

### 6.4 Executables

A program file starts with a 4-byte header: `G8`, then the load address,
little-endian. The code bytes follow. `k_exec` and the shell run a file only
if the load address is at least `APP_START` (`0x6000`), the code is at least
1 byte, and it ends by `0xFFFF`.

## 7. Limits

- One application runs at a time. The tick runs the kernel's handler and the
  application's hook; there is no preemption.
- An application is at most 40KiB (`0x6000`–`0xFFFF`).
- Files are written from the start, and read sequentially or with `f_seek`.
- A script runs at most 65535 lines; the shell then prints "script too
  long" and stops it.
- A path given to a call has at most 39 characters (`PATH_MAX`), and a name
  at most 12. Relative paths can reach directories whose full path is
  longer; there `f_getcwd` returns `E_RANGE` when the path does not fit
  its buffer, and the shell's prompt shows `?`.
- After a reset, the fault code and the PC of a fault are lost.

The kernel in `kernel/` implements this specification, except where an open
issue on the repository records a deviation.
