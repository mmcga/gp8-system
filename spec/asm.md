# GP-8 Assembly Language

This document specifies the GP-8 assembly language and its tools: the
assembler `gp8asm`, which turns source into a flash image, and the
disassembler `gp8dis`, which turns an image back into source. The instruction
set they encode is specified in [isa.md](isa.md).

The assembler is a multi-pass macro assembler. Each pass assembles the whole
program again, using the symbol values from the pass before, until no symbol
changes. This lets a macro choose short or long code depending on how far
away its target is, and lets the assembler leave out library routines that
nothing calls.

## 1. Source

A source file is UTF-8 text. Lines end at LF, CR LF or CR. Everything from a
`;` that is not inside quotes to the end of the line is a comment.

Each line holds at most one statement, optionally preceded by any number of
labels:

```asm
name:   LDX 5           ; label and instruction
.loop:  INC             ; local label
COUNT = 10              ; assignment
        .db 1, 2, 3     ; directive
        STI COUNT, 0    ; macro invocation
        IFZ             ; structured control word
```

| Statement | Form |
|---|---|
| Label | `name:` defines `name` as the current address. A label cannot be followed by `=` or a second `:` |
| Assignment | `name = expr`, `name .equ expr` or `name .set expr` |
| Instruction | A mnemonic from the opcode table, with an operand for `LDX`, `LDY` and `LDR` |
| Directive | A word starting with `.` (section 6) |
| Macro invocation | A macro name followed by its arguments (section 7) |
| Structured word | `IFZ`, `IFNZ`, `ELSE`, `ENDIF`, `DO`, `FOREVER`, `WHILEZ`, `WHILENZ`, `BREAK`, `BREAKZ`, `BREAKNZ` (section 9) |

Mnemonics, directives, macro names and structured words are not case
sensitive. Symbol names are.

## 2. Symbols

A symbol name starts with a letter or `_`, continues with letters, digits,
`_` and `.`, and may not be a mnemonic (in any case). Labels, assignments,
`.equ`, `.var`, `.cvar`, `.banks`, `.pool` and `.func` define symbols. A
symbol can be defined once per pass, except one defined with `.set`, which
`.set` may assign again.

A name that starts with `.` is a *local* name. It is joined to the *scope*,
which is the most recently defined symbol whose name starts with neither `.`
nor `__`. After `scan:`, the local label `.loop` defines and refers to
`scan.loop`. Any defining statement sets the scope, including assignments
and `.var`.

## 3. Expressions

Expressions are integers of at least 64 bits.

### 3.1 Literals

| Form | Value |
|---|---|
| `123`, `1_000` | Decimal |
| `0x1F`, `$1F`, `1Fh` | Hexadecimal. The `h` form must start with a digit (`0FFh`) |
| `0b1010` | Binary |
| `'A'` | The character's code |
| `$` | The address of the current statement, when not followed by a hex digit |

Underscores may separate digits. In character and string literals, a
backslash starts an escape: `\n` (10), `\r` (13), `\t` (9), `\0` (0),
`\\`, `\'`, `\"`, `\f` (12), `\e` (27), `\a` (7), `\b` (8), and `\xHH`
(exactly two hex digits). Any other character after a backslash is an
error. Every character must be at most U+00FF and stands for that byte, so
`"é"` is the byte `0xE9`.

### 3.2 Operators

From lowest to highest precedence; all binary operators group left to right:

| Operators | Meaning |
|---|---|
| `\|\|` | Logical OR (1 or 0) |
| `&&` | Logical AND (1 or 0) |
| `\|` | Bitwise OR |
| `^` | Bitwise XOR |
| `&` | Bitwise AND |
| `==` `!=` | Equality (1 or 0) |
| `<` `<=` `>` `>=` | Signed comparison (1 or 0) |
| `<<` `>>` | Shifts; `>>` rounds toward minus infinity |
| `+` `-` | Addition, subtraction |
| `*` `/` `%` | Multiplication; division and remainder truncate toward zero |
| `-` `+` `~` `!` | Unary minus, plus, complement, logical NOT |

Parentheses group. Division by zero and a negative shift count are errors.

### 3.3 Functions

| Function | Value |
|---|---|
| `lo(e)`, `low(e)` | `e & 0xFF` |
| `hi(e)`, `high(e)` | `(e >> 8) & 0xFF` |
| `defined(name)` | 1 if `name` is already defined in this pass, else 0 |
| `strlen("text")` | The number of bytes in the string |

Function names are not case sensitive.

### 3.4 Symbols in expressions

A symbol reads its value from this pass, or else from the previous pass. In
the first pass an unknown symbol reads as the address of the current
statement, a guess that later passes correct. From the second pass on, a
symbol defined in neither pass is an error.

## 4. Instructions

Each mnemonic assembles to its opcode (isa.md section 4). `LDX`, `LDY` and
`LDR` require one operand expression in −128..255, stored as a byte. Every
other instruction takes no operand.

**The skip rule.** `SKZ` and `SKN` skip exactly one byte. Directly after
one, the assembler rejects:
- a two-byte instruction, whose operand would then run as an opcode;
- a macro invocation or structured word that produces more than one byte.

Data directives (`.db`, `.byte`, `.dw`, `.word`, `.ascii`, `.asciz`,
`.fill`, `.align`, `.incbin`) and `.org` end the check. Labels,
assignments, `.equ`, `.set` and other directives leave it pending. Use
`.skipcheck off` for code that skips into data on purpose, and
`.skipcheck on` to restore the check.

## 5. Output

The location counter starts at 0 in every pass. Code and data may go
anywhere in the 512KiB flash, `0x00000`–`0x7FFFF`; only page 0 (below
`0x10000`) can execute. Writing a flash address twice, or past `0x7FFFF`,
is an error.

| Product | Contents |
|---|---|
| Binary (`-o`, default `SOURCE.bin`) | Bytes from address 0 to the highest byte written; gaps are `0xFF`. With `--full`, 64KiB, or the whole 512KiB when anything lies at `0x10000` or above. A program with no bytes gives an empty file |
| Intel HEX (`--hex`) | Data records of up to 16 consecutive bytes, an extended linear address record (type 04) before the first record of each 64KiB page, and an end record |
| Listing (`-l`) | Below |

The listing has one line per statement that produced bytes or expanded a
macro or structured word. Lines from the prelude itself are left out. Each
line holds the address (four or more hex digits), up to four bytes, and the
source text, indented two spaces per macro level. A line with more than four
bytes continues on further lines of four. Then come the linked and dropped
function blocks, the RAM used, the banks taken, and every symbol not starting
with `__`, sorted without regard to case.

After a successful assembly the assembler prints one summary line:

```
prog.bin: 1234 bytes ROM; RAM: common 20/128 (incl. reserved 4), window main 30; banks 1/62; 5 functions linked, 2 dropped, 4 passes
```

## 6. Directives

| Directive | Effect |
|---|---|
| `.org addr` | Set the location counter, 0..`0x7FFFF` |
| `.db v, ...` / `.byte` | Emit bytes. Each item is an expression in −128..255 or a `"string"` |
| `.dw v, ...` / `.word` | Emit little-endian words in −32768..`0xFFFF` |
| `.ascii "s"` / `.asciz "s"` | Emit a string, or a string and a 0 byte |
| `.fill n[, v]` | Emit `n` copies of `v` (default 0) |
| `.align n[, v]` | Emit copies of `v` (default 0) up to the next multiple of `n` |
| `name .equ v` / `.equ name, v` | Define `name` |
| `name .set v` / `.set name, v` | Define or redefine `name` |
| `.var name[, size]` | Allocate `size` (default 1) bytes of scratch RAM (section 10) |
| `.cvar name[, size]` | Allocate in the common area only |
| `.reserve start[, len]` | Keep `.var` allocations out of `start`..`start+len−1` |
| `.rorg addr` | Start `.var` window searches at `addr` |
| `.pool name` | Allocate window variables in their own bank; `.pool main` returns to bank 0 |
| `.banks name[, n]` | Take `n` (default 1) consecutive banks; `name` is the first |
| `.seg name[, start]` | Switch to another location counter (section 12) |
| `.include "file"` | Assemble a file here |
| `.import name` | Include `name`, adding `.asm` when it has no extension |
| `.incbin "file"` | Emit a file's bytes |
| `.once` | Skip the rest of this file if it was already read this pass |
| `.func name[, alias...]` ... `.endf` | A function block (section 11) |
| `.keep name, ...` | Keep the named function blocks |
| `.macro` ... `.endm` | Define a macro (section 7) |
| `.exitm` | Leave the current macro expansion |
| `.rept n` ... `.endr` | Assemble the body `n` times |
| `.if e` / `.elif e` / `.else` / `.endif` | Conditional assembly (section 8) |
| `.ifdef name` / `.ifndef name` | Assemble if `name` is (not) yet defined in this pass |
| `.error msg` | Report an error |
| `.warning msg` | Report a warning |
| `.assert e[, msg]` | Report an error unless `e` is nonzero |
| `.skipcheck on\|off` | Enable or disable the skip rule (section 4) |
| `.end` | Stop the pass here |

Messages are a quoted string or bare text. `.if`, `.ifdef`, `.ifndef`,
`.elif`, `.else`, `.endif`, `.macro`, `.func` and `.rept` are recognized only
as the first word of a line, without a label.

## 7. Macros

```asm
.macro NAME [param[=default], ...]
        body
.endm
```

A macro can be used anywhere in the source, also before its definition,
whose value then comes from the previous pass. A later definition with the
same name replaces an earlier one. A name may not be a mnemonic or a
structured word. Macros may define macros and may invoke themselves, to a
nesting depth of 60.

An invocation's arguments are separated by commas outside quotes and
parentheses. An empty or missing argument takes the parameter's default,
and a parameter with no default must be given. In an argument, `$` (not
followed by a hex digit and not inside quotes) means the address of the
invocation, and is fixed as that number before substitution.

Each body line is rewritten before it is assembled:

| In the body | Becomes |
|---|---|
| `\name`, not followed by a letter, digit or `_` | The argument text |
| `\{name}` | The argument text, so it can be followed by letters |
| `\@` | A number unique to this expansion |
| `%%label` | `__NAME_id_label`, a label private to this expansion |

Longer parameter names are matched first. The substitution is textual: an
argument is inserted as written, so `(\v)` keeps an expression argument
together.

## 8. Conditional assembly and repetition

`.if e` assembles the lines up to the matching `.elif`, `.else` or `.endif`
when `e` is nonzero. `.elif e` assembles its lines when no earlier branch
was taken and `e` is nonzero; `.else` when no earlier branch was taken.
Conditionals nest. Inside a branch that is not assembled, nested
conditionals are tracked but not evaluated, and macro definitions, function
blocks and repetitions are skipped whole. Each conditional must close within
the file or macro body that opened it.

`.rept n` assembles its body `n` times; `n` of 0 or less assembles nothing.

## 9. Structured control flow

These words build branches and loops from the prelude's `BZ`, `BNZ` and `J`
macros. They test the active accumulator X, take no operands, and nest.

| Words | Meaning |
|---|---|
| `IFZ` ... [`ELSE` ...] `ENDIF` | Run the first block if X = 0, else the second |
| `IFNZ` ... [`ELSE` ...] `ENDIF` | Run the first block if X ≠ 0, else the second |
| `DO` ... `FOREVER` | Loop forever |
| `DO` ... `WHILEZ` | Loop while X = 0 |
| `DO` ... `WHILENZ` | Loop while X ≠ 0 |
| `BREAK`, `BREAKZ`, `BREAKNZ` | Leave the innermost `DO` loop always, if X = 0, if X ≠ 0 |

The words clobber Y. X is kept where a branch falls through, but a far
branch that is taken, and the jumps that `ELSE` and `FOREVER` make, clobber
X as well.

## 10. Scratch RAM allocation

`.var` and `.cvar` hand out scratch-RAM addresses (isa.md section 3.3); they
do not initialize the RAM. Allocation is first fit:

- **`.cvar`** searches the common area, `0x00`–`0x7F`.
- **`.var`** searches from the `.rorg` address (when one is set and nonzero)
  up to `0xFF`, then `0x80`–`0xFF`, then `0x00`–`0xFF`. In a pool other
  than `main` it searches only the window, `0x80`–`0xFF` (from the `.rorg`
  address when that is in the window): a variable there that fell into the
  common area would be shared with every bank, so a full window is an
  error.

A candidate must avoid:
- common addresses allocated in any pool;
- window addresses (`0x80`–`0xFF`) allocated in the current pool;
- addresses reserved with `.reserve`, in this pass or the previous one.

Each pool is the window of a different bank, so pools can reuse the same
window addresses. The main pool is bank 0. The first `.pool name` takes the
next free bank and defines `BANK_name` as its number. `.banks` takes
consecutive banks from the same supply, which starts at bank 2 and ends at
bank 63. Neither executes `SBK`: the program selects banks itself.

## 11. Function blocks

```asm
.func name[, alias...]
        body
.endf
```

A function block is assembled only when something outside it refers to it.
The assembler records which symbols each block, and the code outside all
blocks, refers to. A block is *live* when one of its names (`name` or an
alias), or any symbol defined in it, is referred to by code outside all
blocks, by `.keep`, or by another live block. The next pass assembles only
the live blocks. The first pass assembles every block, and `--no-strip`
keeps every block always. A dropped block uses no flash and no RAM.

`name` is defined as the block's start address unless the body defines
`name` as a label itself. Aliases must be labels in the body. Blocks do not
nest.

## 12. Segments

`.seg name[, start]` saves the location counter of the current segment and
switches to segment `name`. A segment's first `.seg` sets its start: the
given address or, without one, the end of segment `code` in the previous
pass, rounded up to a multiple of 256. Code starts in segment `code`. When
more than one segment exists, `__code_end` holds the end of segment `code`.

## 13. Files

`.include`, `.import`, `.incbin` and the prelude are looked up in this order:
1. the directory of the file that names them;
2. the directory of the main source file;
3. each `-I` directory, in order;
4. the library directory: `$GP8_LIB`, or `../lib` beside the `gp8asm`
   program.

Unless `--no-prelude` is given, each pass begins by including `prelude.inc`
(section 15). Includes nest at most 20 deep.

## 14. Passes and errors

Each pass resets every symbol, macro, allocation and output byte, then
assembles the prelude and the main file from the top. After a pass, if the
set of symbols and all their values equal those of the previous pass, the
assembly is complete. Otherwise another pass runs, up to 40. A program
whose addresses keep changing (a short/long choice that oscillates) is an
error.

An error in a statement is reported, and the pass continues with the next
statement. An error in conditional or block structure abandons the rest of
the enclosing file or macro body. Only the errors of the final pass are
reported, each as `file:line: error: message`. For a line that came from a
macro or structured word, ` (from file:line)` follows `file:line` once for
each level of invocation. If there is any error, no output is written and
`gp8asm` exits with status 1.

## 15. The standard prelude

`lib/prelude.inc` defines the control-character constants `BEL`, `BS`,
`TAB`, `LF`, `FF`, `CR` and `ESC` (and `OP_LDX`, `OP_CLR`), and these
macros. Every macro leaves `SEL` as it found it. Sizes are in bytes.

| Macro | Effect | Clobbers | Size |
|---|---|---|---|
| `CLRY` | Y ← 0 | | 2 |
| `PSHY` / `POPY` | Push Y / Y ← pop | | 3 |
| `LD a` / `ST a` | X ← RAM[a] / RAM[a] ← X | `ST`: Y | 2 / 3 |
| `LD2 a, b` | X ← RAM[a], Y ← RAM[b] | | 6 |
| `MOVM d, s` | RAM[d] ← RAM[s] | X, Y | 5 |
| `INCM a` / `DECM a` | RAM[a] ± 1; X ← result | Y | 4 |
| `LDP p` / `STP p` | X ← RAM[RAM[p]] / RAM[RAM[p]] ← X | `STP`: Y | 3 / 6 |
| `STI a, v` | RAM[a] ← v | X, Y | 5 |
| `LDIND` | X ← RAM[X] | | 1 |
| `ADDI` `SUBI` `ANDI` `ORI` `XORI v` | X ← X op v | Y | 3 |
| `NEG` | X ← −X | | 2 |
| `NOTB` | X ← 1 − X for X = 0 or 1 | | 2 |
| `ISZ` / `ISNZ` | X ← (X = 0) / (X ≠ 0) | `ISZ`: Y | 3 / 5 |
| `EQI` `NEI` `LTI` `GEI` `GTI` `LEI v` | X ← (X op v), unsigned | Y | 3–6 |
| `SLTI v` / `SGTI v` | X ← (X < v) / (X > v), signed | Y | 6 / 7 |
| `JR t` / `JP t` / `J t` | Short (±127) / far / either jump | `JR`: X; `JP`: X, Y | 3 / 5 / 3 or 5 |
| `BZS` `BNZS t` | Short branch if X = 0 / ≠ 0; X kept | Y | 3 |
| `BZL` `BNZL t` | Far branch if X = 0 / ≠ 0 | Y; taken: X, Y | 8 |
| `BZ` `BNZ t` | Short or far branch, chosen by distance | Y; far taken: X, Y | 3 or 8 |
| `BZK` `BNZK t` | Short branch keeping Y | X | 8 |
| `JEQ` `JNE` `JLT` `JGE` `JGT` `JLE v, t` | Compare X with v (unsigned) and branch | X, Y | |
| `SKIP4NZ` / `SKIP4Z` | Skip the next 4 bytes if X ≠ 0 / X = 0 | X | 4 |
| `ZAPX` | RAM[X] ← 0 | Y | 4 |
| `INC16 a` / `DEC16 a` / `SET16 a, v` | 16-bit little-endian RAM word | X, Y | |
| `CALL t` | `CAL` to t: push the return address (high, then low) and jump | X, Y | 5 |
| `CALLV v` | Call the address held in RAM[v], RAM[v+1] | X, Y | 9 |
| `RET` | `PLL`, `PPC`; A and B kept | | 2 |
| `SAVERET s` / `RETFROM s` | Move the return address to RAM[s..s+1] / return through it | X, Y | 8 / 11 |
| `PUSHI v` / `DROP` / `DUP` | Push v / discard top / duplicate top | X | 3 / 1 / 2 |
| `DJNZ a, t` | RAM[a] − 1; branch while not zero | X, Y | |
| `LPMP a` / `LPMI addr` | X ← flash at RAM16[a] / at `addr` (current PAGE) | Y | 5 |
| `LOOKUP16 t` / `HEXDIGIT` | X ← table[X] (16-aligned table) / hex digit of X | Y | 9 |
| `PUTI c` / `NEWLINE` / `CLS` / `BELL` | Output c / LF / FF / BEL | X | 3 |
| `AT r, c` / `CLREOL` / `CURSOR f` | Cursor position / clear to end of row / cursor style | X | 12 / 6 / 9 |
| `CATCH v` / `UNWIND v` | Save SP in RAM16[v] / pop back to it | X, Y | |
| `BANK v` | BANK ← v | X | 3 |
| `PRINT s` `PRINTLN s` `PUTHEX` `PUTDEC` `DEFCHAR c, r0..r7` | Call library output routines (`putsi`, `puthex`, `putdec`, `defchari`, which the program must include) | X, Y | |

## 16. The disassembler

`gp8dis IMAGE [--org ADDR] [-o OUT]` reads a raw image (loaded at `--org`,
default 0) or an Intel HEX file. It writes source that `gp8asm` assembles
back to the same bytes:

- one instruction per line, with its address and bytes in a comment;
- `.db` for an invalid opcode, or for a two-byte opcode whose operand is
  missing;
- `.fill n, $FF` for 16 or more consecutive erased bytes;
- `.org` at the start and after each gap in a HEX file;
- `.skipcheck off` at the top, since a binary may skip into any byte.
