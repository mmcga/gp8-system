# GP-8 Instruction Set Architecture

This document specifies the GP-8, an 8-bit computer with two accumulators, a
separate hardware byte stack, banked scratch RAM, a 64KiB code RAM loaded from
a 512KiB flash, byte-wide input and output queues, and one interrupt source.
It defines the architectural state, the encoding and meaning of every
instruction, the faults, the interrupt, the devices the CPU can observe, and a
reference timing model that makes execution deterministic to the cycle.
The CPU has two modes: kernel mode, in which every instruction works as
described, and user mode, in which every fetch and memory access is checked
against a fixed map and a fault enters the kernel instead of stopping the
machine (§12).

The C simulator in [`sim/`](../sim) implements this document.

## 1. Conventions

| Notation | Meaning |
|---|---|
| `0x2A` | Hexadecimal |
| `X`, `Y` | The active and inactive accumulator: `X = A, Y = B` when `SEL = 0`; `X = B, Y = A` when `SEL = 1` |
| `X ← e` | Write the active accumulator |
| `a ‖ b` | Concatenation, `a` high (`X ‖ Y` is a 16-bit value with `X` as the high byte) |
| `⊕` | Exclusive OR |
| `sext(v)` | The byte `v` read as a two's-complement value, −128 to 127 |
| `CODE[PC++]` | Read `CODE[PC]`, then `PC ← PC + 1` |
| `STACK[SP++] ← v` | Push: `STACK[SP] ← v`, then `SP ← SP + 1` |
| `v ← STACK[--SP]` | Pop: `SP ← SP − 1`, then `v ← STACK[SP]` |
| `(c)` | 1 if condition `c` holds, else 0 |

Byte arithmetic is modulo 256. PC arithmetic is modulo 65536. Comparisons are
unsigned. A register or memory cell that an operation does not name is left
unchanged.

## 2. Architectural state

| Name | Width | Reset value | Description |
|---|---|---|---|
| `A`, `B` | 8 | 0 | Accumulators |
| `SEL` | 1 | 0 | Accumulator selector |
| `PC` | 16 | 0 | Program counter, addresses `CODE` |
| `IR` | 8 | 0 | Opcode of the current (or most recent) instruction |
| `MODE` | 1 | 0 | 0 = kernel, 1 = user (§12) |
| `KSP`, `USP` | 13 | 0 | Depths of the kernel stack and the user stack, 0 to 8191 |
| `SP` | | | Names the current mode's stack depth: `KSP` in kernel mode, `USP` in user mode |
| `LAT` | 8 | 0 | Return-address low-byte latch, loaded by `PLL` and `RTI` |
| `BANK` | 8 | 0 | Selects what scratch addresses `0x80`–`0xFF` show (§3.3) |
| `PAGE` | 3 | 0 | Flash page for `LPM`, `SPM` and `SER` |
| `SSEL`, `SPAGE`, `IMODE` | 1, 3, 1 | 0 | `SEL`, `PAGE` and `MODE` saved by interrupt entry |
| `SMODE` | 1 | 0 | `MODE` saved by `SYS` and by a user-mode fault (§12.3) |
| `EPC` | 16 | 0 | The address `RTE` returns to |
| `CAUSE` | 8 | 0 | Why the kernel was last entered at `0x0080` (§12.3) |
| `FADDR` | 16 | 0 | The address a user-mode fault concerned (§12.3) |
| `S` | 2 | `FETCH` | Controller state: `FETCH`, `EXECUTE`, `HALTED`, `FAULTED` |
| `F` | 3 | 0 | Fault code of a fault in kernel mode, 1–5 (§7); 0 means no fault. A fault in user mode, including F06–F09, which only user mode has, goes to `CAUSE` instead |
| `WAIT` | 1 | 0 | Set while `INP`, `OUT`, `SPM` or `SER` waits |
| `SPW` | 1 | 0 | Set while `SPM` or `SER` waits for the flash |
| `WRITE` | 1 | on | Front-panel switch; flash writes fault while it is off. Not changed by reset |

There are no condition flags. Comparisons leave 0 or 1 in `X`, and every
conditional instruction tests `X` against zero. No instruction reads `PAGE`
or `SEL` directly.

## 3. Memory

| Space | Size | Addressed by |
|---|---|---|
| `CODE` | 64KiB | `PC`, instruction operands, page-0 `LPM`, `SCM` |
| `FLASH` | 512KiB: 8 pages of 64KiB, 4KiB sectors | `LPM`, `SPM`, `SER` as `PAGE ‖ X ‖ Y` |
| `KSTACK`, `USTACK` | 8191 bytes each | `KSP` and `USP` only |
| `SRAM` | 8KiB: 64 blocks of 128 bytes | Scratch addresses through `BANK` |
| `XRAM` | 16KiB: 128 blocks of 128 bytes | Scratch addresses through `BANK` |
| `FB` | 1KiB | Scratch addresses through `BANK` |

### 3.1 Code RAM and flash

Instructions execute only from `CODE`. At power-on `CODE` is a copy of flash
page 0 (`FLASH[0x00000..0x0FFFF]`). From then on the two differ only where
`SCM` has stored a byte. `SPM` and `SER` on page 0 write through: after the
flash operation, each `CODE` byte they affect is set to the new flash byte.

Erased flash reads `0xFF`. `0xFF` is an invalid opcode, so a program that runs
into erased memory faults at once.

Flash page 0, addresses `0x0000`–`0x0FFF`, is the protected core. `SPM` and
`SER` with `PAGE = 0` and `X < 0x10` fault F03, and so does `SCM` with
`X < 0x10` whatever `PAGE` holds. No instruction can change the core.

### 3.2 Stack

There are two stacks, `KSTACK` for kernel mode and `USTACK` for user mode,
separate memories reached only through the stack instructions. `STACK`
names the current mode's stack and `SP` its depth: 0 is empty and 8191 is
full. Lowering `SP` does not erase the bytes above it. A program in user
mode cannot reach the kernel stack at all.

### 3.3 Scratch RAM

`REA`, `WRI`, `LDR` and `RDX` take an 8-bit scratch address `a`. `RAM[a]`
denotes the cell it selects:

| Condition | `RAM[a]` |
|---|---|
| `a < 0x80` | `SRAM[a]`, the common area, the same in every bank |
| `a ≥ 0x80`, `BANK < 64` | `SRAM[((BANK ⊕ 1) << 7) ‖ (a & 0x7F)]` |
| `a ≥ 0x80`, `64 ≤ BANK < 72` | `FB[((BANK − 64) << 7) + (a & 0x7F)]` |
| `a ≥ 0x80`, `72 ≤ BANK < 127` | None: reads `0xFF`, writes are ignored |
| `a ≥ 0x80`, `BANK = 127` | Media register `a & 0x7F` (§9.4) |
| `a ≥ 0x80`, `BANK ≥ 128` | `XRAM[(((BANK ⊕ 1) & 0x7F) << 7) + (a & 0x7F)]` |

With `BANK = 0` (the reset value) the window is SRAM block 1, so addresses
`0x00`–`0xFF` are 256 consecutive SRAM bytes. `BANK = 1` shows block 0, so
its window aliases the common area.

## 4. Encoding

An instruction is one opcode byte. `LDX`, `LDY`, `LDR` and `SYS` take one
operand byte, which follows the opcode in `CODE`. Opcodes `0x00`–`0x41` are
defined. Every other byte (`0x42`–`0xFF`) faults F04 when executed.

| | +0 | +1 | +2 | +3 | +4 | +5 | +6 | +7 |
|---|---|---|---|---|---|---|---|---|
| **0x00** | NOP | HLT | SEL | LDA | CLR | INC | DEC | DBL |
| **0x08** | SHR | NOT | BTS | SKZ | SKN | JMP | PSH | POP |
| **0x10** | PEK | EMP | SEM | FUL | INP | OUT | ADD | SUB |
| **0x18** | IEM | OFU | AND | BOR | XOR | CPY | XCH | SWN |
| **0x20** | GTO | LTU | LPM | EQU | REA | WRI | PCL | PCH |
| **0x28** | ROL | ROR | LDX n | LDY n | JZ | JNZ | SPL | PLL |
| **0x30** | PPC | CLI | CLO | SBK | GBK | SPH | LDR n | RDX |
| **0x38** | SPM | SPG | SER | SCM | RTI | SYS n | RTE | GSR |
| **0x40** | SSR | CAL | | | | | | |

## 5. Execution

Execution advances in *cycles*. Each cycle is one of the following, chosen in
this order:

```
cycle():
    if interrupt_due():                    -- §8
        enter_interrupt()
    elif S = FETCH:
        if MODE = user and PC < 0x6000:    -- §12.2
            user fault F08 at PC
        else:
            IR ← CODE[PC++]
            S ← FETCH
            execute(IR)                    -- §6
    elif S = EXECUTE:                      -- retry a waiting instruction
        S ← FETCH
        execute(IR)
    else:                                  -- HALTED or FAULTED
        no cycle takes place
    advance the devices by one cycle       -- §10
```

During `execute`, `PC` already points past the opcode, and past the operand
byte once an operand has been read. An instruction that cannot finish sets
`WAIT` and `S ← EXECUTE`; the next cycle runs it again from the start. Only
`INP`, `OUT`, `SPM` and `SER` wait. A cycle *completes an instruction* unless
it leaves `S = EXECUTE`, and an interrupt entry counts as one instruction.

`HLT` sets `S ← HALTED`. The machine leaves `HALTED` only when the front
panel's RUN or STEP sets `S ← FETCH`; execution then continues after the
`HLT`. `FAULTED` is left only by reset.

## 6. Instructions

### 6.1 Data movement

| Op | Mnemonic | Operation |
|---|---|---|
| 0x2A | `LDX n` | `X ← CODE[PC++]` |
| 0x2B | `LDY n` | `Y ← CODE[PC++]` |
| 0x04 | `CLR` | `X ← 0` |
| 0x1D | `CPY` | `X ← Y` |
| 0x03 | `LDA` | `X ← A` (no effect when `SEL = 0`) |
| 0x1E | `XCH` | `A ↔ B`; `SEL` unchanged |
| 0x02 | `SEL` | `SEL ← SEL ⊕ 1` |

### 6.2 Arithmetic and logic

| Op | Mnemonic | Operation |
|---|---|---|
| 0x16 | `ADD` | `X ← X + Y` |
| 0x17 | `SUB` | `X ← X − Y` |
| 0x05 | `INC` | `X ← X + 1` |
| 0x06 | `DEC` | `X ← X − 1` |
| 0x07 | `DBL` | `X ← X[6:0] ‖ 0` |
| 0x08 | `SHR` | `X ← 0 ‖ X[7:1]` |
| 0x28 | `ROL` | `X ← X[6:0] ‖ X[7]` |
| 0x29 | `ROR` | `X ← X[0] ‖ X[7:1]` |
| 0x1F | `SWN` | `X ← X[3:0] ‖ X[7:4]` |
| 0x1A | `AND` | `X ← X AND Y` |
| 0x1B | `BOR` | `X ← X OR Y` |
| 0x1C | `XOR` | `X ← X ⊕ Y` |
| 0x09 | `NOT` | `X ← X ⊕ 0xFF` |
| 0x0A | `BTS` | `X ← X AND 1` |
| 0x23 | `EQU` | `X ← (X = Y)` |
| 0x21 | `LTU` | `X ← (X < Y)` |

### 6.3 Control flow

| Op | Mnemonic | Operation |
|---|---|---|
| 0x0D | `JMP` | `PC ← PC + sext(X)` |
| 0x2C | `JZ` | if `X = 0`: `PC ← PC + sext(Y)` |
| 0x2D | `JNZ` | if `X ≠ 0`: `PC ← PC + sext(Y)` |
| 0x20 | `GTO` | `PC ← X ‖ Y` |
| 0x41 | `CAL` | if `SP > 8189`: F02; else `STACK[SP++] ← PC[15:8]`, `STACK[SP++] ← PC[7:0]`, `PC ← X ‖ Y` |
| 0x0B | `SKZ` | if `X = 0`: `PC ← PC + 1` |
| 0x0C | `SKN` | if `X ≠ 0`: `PC ← PC + 1` |
| 0x26 | `PCL` | `X ← PC[7:0]` |
| 0x27 | `PCH` | `X ← PC[15:8]` |
| 0x2F | `PLL` | if `SP = 0`: F01; else `LAT ← STACK[--SP]` |
| 0x30 | `PPC` | if `SP = 0`: F01; else `PC ← STACK[--SP] ‖ LAT` |
| 0x3C | `RTI` | if `SP < 2`: F01; else `LAT ← STACK[--SP]`, `PC ← STACK[--SP] ‖ LAT`, `SEL ← SSEL`, `PAGE ← SPAGE`, `MODE ← IMODE`, interrupts enabled (§8) |
| 0x3D | `SYS n` | Enter the kernel at `0x0080` with `CAUSE ← 0x80 OR n` (§12.3) |
| 0x3E | `RTE` | `PC ← EPC`, `MODE ← SMODE` (§12.3) |
| 0x01 | `HLT` | `S ← HALTED` |
| 0x00 | `NOP` | None |

`JMP` with `X = 0` continues with the next instruction, and `X = 0xFF`
jumps to the `JMP` itself. `SKZ` and `SKN` skip exactly one byte, so skipping
a two-byte instruction runs its operand as an opcode.

A subroutine call pushes the return address high byte first, then the low
byte, and jumps: `CAL` does both, pushing the address after itself, the
way interrupt entry pushes `PC` (§8). `PLL` then `PPC` returns. None of
them changes `A`, `B` or `SEL`, so a subroutine can return results in the
accumulators. `CAL` checks for room for both bytes first: on a fault it
pushes nothing.

### 6.4 Stack

| Op | Mnemonic | Operation |
|---|---|---|
| 0x0E | `PSH` | if `SP = 8191`: F02; else `STACK[SP++] ← X` |
| 0x0F | `POP` | if `SP = 0`: F01; else `X ← STACK[--SP]` |
| 0x10 | `PEK` | if `SP ≠ 0`: `X ← STACK[SP − 1]` |
| 0x11 | `EMP` | `SP ← 0` |
| 0x12 | `SEM` | `X ← (SP = 0)` |
| 0x13 | `FUL` | `X ← (SP = 8191)` |
| 0x2E | `SPL` | `X ← SP[7:0]` |
| 0x35 | `SPH` | `X ← SP[12:8]` |

### 6.5 Scratch RAM

| Op | Mnemonic | Operation |
|---|---|---|
| 0x36 | `LDR n` | `X ← RAM[CODE[PC++]]` |
| 0x37 | `RDX` | `X ← RAM[X]` |
| 0x24 | `REA` | `X ← RAM[Y]` |
| 0x25 | `WRI` | `RAM[Y] ← X` |
| 0x33 | `SBK` | `BANK ← X` |
| 0x34 | `GBK` | `X ← BANK` |

### 6.6 Code RAM and flash

Let `addr = PAGE ‖ X ‖ Y` (19 bits).

| Op | Mnemonic | Operation |
|---|---|---|
| 0x39 | `SPG` | `PAGE ← X[2:0]` |
| 0x22 | `LPM` | `X ← FLASH[addr]` if `PAGE ≠ 0`; `X ← CODE[X ‖ Y]` if `PAGE = 0` |
| 0x38 | `SPM` | Program one flash byte (below) |
| 0x3A | `SER` | Erase one flash sector (below) |
| 0x3B | `SCM` | if `SP = 0`: F01; elif `X < 0x10`: F03; else `CODE[X ‖ Y] ← STACK[--SP]` |

`SPM` and `SER` run in two phases. Faults are decided in the first cycle,
before anything changes:

```
SPM, first cycle:
    if SP = 0: F01
    elif WRITE is off or (PAGE = 0 and X < 0x10): F03
    else:
        d ← STACK[--SP]
        FLASH[addr] ← FLASH[addr] AND d        -- programming only clears bits
        if addr < 0x10000: CODE[addr] ← FLASH[addr]
        flash busy for 10 cycles; SPW ← 1; WAIT ← 1; S ← EXECUTE

SER, first cycle:
    if WRITE is off or (PAGE = 0 and X < 0x10): F03
    else:
        every byte of the 4KiB sector holding addr ← 0xFF, in FLASH and,
        for page 0, in CODE
        flash busy for 25000 cycles; SPW ← 1; WAIT ← 1; S ← EXECUTE

later cycles (SPW = 1):
    if the flash is busy: S ← EXECUTE          -- keep waiting
    else: SPW ← 0; WAIT ← 0                    -- the instruction completes
```

With the reference timing (§10), `SPM` occupies 11 cycles and `SER` 25001.
`SCM` changes only `CODE`: it does not touch the flash, does not wait, and
ignores `PAGE` and `WRITE`.

### 6.7 Console I/O

| Op | Mnemonic | Operation |
|---|---|---|
| 0x14 | `INP` | if the input queue is empty: wait; else `X ←` the oldest input byte, removed from the queue |
| 0x15 | `OUT` | if the output queue holds 256 bytes: wait; else append `X` to the output queue |
| 0x18 | `IEM` | `X ← (input queue empty)` |
| 0x19 | `OFU` | `X ← (output queue holds 256 bytes)` |
| 0x31 | `CLI` | Empty the input queue (a half-typed keypad entry is kept) |
| 0x32 | `CLO` | Empty the output queue, clear the display (§9.2) and make the display controller busy for 1600 cycles |

`INP` and `OUT` clear `WAIT` when they complete.

### 6.8 Mode registers

`GSR` and `SSR` reach the registers of §12 by a number in `Y`:

| `Y` | Register |
|---|---|
| 0 | `CAUSE` |
| 1, 2 | `EPC` bits 7–0, 15–8 |
| 3, 4 | `FADDR` bits 7–0, 15–8 |
| 5 | `SMODE` (bit 0) |
| 6, 7 | `USP` bits 7–0, 12–8 |
| 8 | The user stack: `SSR` pushes `X` onto it (`USTACK[USP++] ← X`, F02 if `USP = 8191`), `GSR` pops it (`X ← USTACK[--USP]`, F01 if `USP = 0`) |

| Op | Mnemonic | Operation |
|---|---|---|
| 0x3F | `GSR` | `X ←` register `Y`; other numbers read 0 |
| 0x40 | `SSR` | register `Y ← X`; other numbers are ignored |

With register 8 the kernel can put a return address on a program's stack
before it starts it, and read what a program left there.

## 7. Faults

In kernel mode a fault sets `F` and `S ← FAULTED`, and the faulting
instruction has no other effect: nothing is popped, pushed or stored. Then
`PC` holds the address of the faulting instruction's opcode. A fault during
interrupt entry leaves `PC` unchanged. Software cannot catch a fault in
kernel mode; only reset clears it.

In user mode a fault instead enters the kernel (§12.3). It still has no
other effect, and `EPC` holds the address of the faulting instruction.

| Code | Cause |
|---|---|
| F01 | `POP`, `PLL`, `PPC`, `SPM` or `SCM` with `SP = 0`; `RTI` with `SP < 2` |
| F02 | `PSH` with `SP = 8191`; `CAL` or interrupt entry with `SP > 8189` |
| F03 | `SPM` or `SER` with `WRITE` off, or with `PAGE = 0` and `X < 0x10`; `SCM` with `X < 0x10` |
| F04 | Invalid opcode, `0x42`–`0xFF` |
| F05 | Illegal controller state. Reserved for hardware; cannot occur in the architecture |
| F06 | User mode: a write outside the user-mode map (§12.2) |
| F07 | User mode: a read outside the user-mode map |
| F08 | User mode: a fetch, of an opcode or an operand, outside the application area |
| F09 | User mode: a kernel-only instruction |

## 8. The tick interrupt

The only interrupt source is the media unit's tick (§9.4). It holds three
pieces of state: the period `P` (register `0xAA`, in milliseconds, 0 = off),
the *enable* (`0xAB` bit 0) and the *pending* flag (`0xAB` bit 1). Reset
clears all three.

A tick sets *pending* at every `P`th millisecond edge of the timer after
`P` was written (§9.4 gives the exact times). An interrupt is *requested*
while both *enable* and *pending* are set. `interrupt_due()` in §5 holds when
an interrupt is requested and one of these is true:

* `S = FETCH`, and `IR` is neither `PLL` nor `RTI`. This keeps `PLL` and
  `PPC` together and runs at least one instruction between two handlers.
* `S = EXECUTE` with `INP` waiting on an empty input queue, or `OUT` waiting
  on a full output queue (and again `IR` is neither `PLL` nor `RTI`). The
  waiting instruction is abandoned first: `PC ← PC − 1`, `WAIT ← 0`,
  `S ← FETCH`. It runs again after the handler returns. The entry below
  comes after this, so if the kernel stack is too full to enter, the
  machine faults with `PC` already at the abandoned instruction.

An interrupt is never taken while `SPM` or `SER` waits, or while the machine
is halted or faulted. Interrupt entry:

```
if KSP > 8189: F ← F02; S ← FAULTED                -- PC unchanged
else:
    IMODE ← MODE; MODE ← kernel                    -- the kernel stack from here
    STACK[SP++] ← PC[15:8]
    STACK[SP++] ← PC[7:0]
    SSEL ← SEL; SPAGE ← PAGE; SEL ← 0; PAGE ← 0
    enable ← 0; pending ← 0
    PC ← 0x0008
```

From user mode, the return address therefore goes on the kernel stack, and
`RTI` returns to user mode.

The stack then holds a return address exactly as a call leaves it. `RTI`
restores `PC`, `SEL` and `PAGE` and sets *enable*. The handler must save and
restore anything else it changes: `A`, `B`, `BANK` and scratch RAM. Because
`SEL = 0` at entry, `PSH` saves `A` first. Entry clears *enable*, and the
shadows hold one level, so handlers do not nest.

Writing *enable* with *pending* already set requests an interrupt, which is
taken before the next instruction.

## 9. Devices

### 9.1 Input

The input queue holds up to 256 bytes. Bytes arrive from the keypad or from a
host keyboard; nothing is echoed.

The hex keypad builds an *entry* of up to two hex digits. A third digit
pushes out the oldest. ENTER appends the entry to the queue and clears it.
ENTER does nothing if no digit was typed, and when the queue is full it is
refused and the entry is kept. CLEAR INPUT discards the entry.

Text input queues each character's Latin-1 code. Enter sends CR (`0x0D`) and
Backspace sends BS (`0x08`). Cursor keys send single bytes: Up `0x11`,
Down `0x12`, Left `0x13`, Right `0x14`, PgUp `0x15`, PgDn `0x16`,
Home `0x17`, End `0x18`, Delete `0x7F`.

### 9.2 Output and the display

`OUT` appends bytes to a 256-byte output queue. A display controller removes
them one at a time (§10). The display is 128×64 dots, shown as a text grid of
8 rows by 32 columns of 4×8-dot cells.

The display keeps this state:
- the cell grid;
- the cursor (`row`, `col`);
- a *pending* mark: none, *wrap* or *newline*;
- an escape-sequence buffer;
- the glyph table;
- the cursor style;
- the framebuffer mode bit (§9.3).

The controller processes each byte as follows.

| Byte | Effect |
|---|---|
| `0x00` | Ignored |
| `0x07` BEL | Visual bell: the display blanks for 100ms |
| `0x08` BS | If *pending* is set, clear it. Otherwise move back one cell, from column 0 to the end of the previous row (no move at row 0, column 0); nothing is erased |
| `0x09` TAB | Resolve *pending*, then move to the next column that is a multiple of 4. Past column 31: stay on column 31 and set *pending* to *wrap* |
| `0x0A` LF | If *pending* is *newline*, advance a row first. Then set *pending* to *newline* |
| `0x0C` FF | Clear the grid, home the cursor, clear *pending* and any escape sequence. Glyphs are kept |
| `0x0D` CR | If *pending* is *wrap*: clear it and go to column 0. If *pending* is none: go to column 0. If *pending* is *newline*, nothing changes |
| `0x1B` ESC | Start an escape sequence (below) |
| Any other byte | Resolve *pending*, store the byte's cell at the cursor, then advance the column. Writing column 31 instead sets *pending* to *wrap* |

*Resolving* pending, when it is set, advances a row and clears it.
*Advancing a row* sets `col ← 0` and `row ← row + 1`. If `row` would reach
8, the whole grid is cleared and `row ← 0`. The display never scrolls.

A stored cell shows the byte itself when the byte is printable ASCII
(`0x20`–`0x7E`), the arrow `0x1A`, or a defined glyph. Any other byte
stores a box. At reset the defined glyphs are the built-in symbols, at
`0x01`–`0x06`, `0x0B`, `0x0E`–`0x19`, `0x1C`–`0x1F`, `0x7F` and `0xFF`.
Codes `0x80`–`0xFE` start undefined.

Escape sequences, after `ESC`:

| Sequence | Effect |
|---|---|
| `'Y' r c` | Cursor to row `min(r, 7)`, column `min(c, 31)`; clear *pending* |
| `'K'` | Unless *pending* is *wrap*, blank the row from the cursor to column 31; the cursor stays |
| `'D' code r0 … r7` | If `code` is a built-in symbol or `0x80`–`0xFF`, define its glyph from eight rows, top first; each row's low 4 bits are its dots, bit 3 the left one. Other codes are consumed and ignored |
| `'C' f` | Cursor style `f & 7`: bit 0 shows the cursor, bit 1 makes it blink (500ms half-period), bit 2 draws an inverse block instead of an underline. The cursor starts hidden |
| Any other byte `x` | The `ESC` is dropped and `x` is processed as an ordinary byte |

### 9.3 Framebuffer

Banks 64 to 71 map the 1KiB framebuffer `FB`. It holds 64 rows of 16 bytes,
and the most significant bit of each byte is the leftmost of its 8 dots.
While media register `0x80` bit 0 is set, the display shows `FB` instead of
the text grid. The grid is kept and returns when the bit is cleared.

### 9.4 Media registers (bank 127)

Addresses are scratch addresses with `BANK = 127`. Unlisted addresses read
`0xFF` and ignore writes.

| Address | Read | Write |
|---|---|---|
| `0x80` | Display mode: bit 0 is 1 while the framebuffer is shown | Bit 0 selects the framebuffer |
| `0x81` | `0x80` (display ready) | None |
| `0x82` | `0x00` | Any value clears `FB` to zeros |
| `0x90` | Sound control | `value & 7`: bit 0 enable, bit 1 PCM, bit 2 four-voice synthesizer |
| `0x91` | Tone divisor, low byte in use | Stage the low byte |
| `0x92` | Tone divisor, high byte | Set the divisor to `value ‖ staged low byte` |
| `0x93` | Tone volume | `value & 0x7F` |
| `0x94` | PCM sample | Set the sample (128 is silence) |
| `0xA0` | MIDI status: `0x82`, plus bit 0 if received data is waiting, bit 2 on receive overflow, bit 3 on a port error | None |
| `0xA1` | Next received MIDI byte, or `0xFF` if none | Send a byte to the MIDI output |
| `0xA2` | `0xFF` | Bit 0 turns off the notes that are sounding; bit 1 empties the receive queue and clears the overflow and error flags |
| `0xA8` | Timer low byte, and latch the high byte into `0xA9` | None |
| `0xA9` | Latched timer high byte | None |
| `0xAA` | Tick period `P` | Set `P` and restart the tick (below) |
| `0xAB` | `pending << 1 ‖ enable` | *enable* ← bit 0; if bit 1 is set, *pending* ← 0 |
| `0xC0`–`0xDF` | Synthesizer voice registers (below) | Synthesizer voice registers |
| `0xFE` | Capabilities: `0x07` (timer, MIDI, synthesizer) | None |
| `0xFF` | Feature ID `0xA1` | None |

Voice `v` (0 to 3) occupies `0xC0 + 8v` to `0xC7 + 8v`:

| Offset | Read | Write |
|---|---|---|
| +0 | Phase step bits 7–0 | Stage bits 7–0 (one staging register shared by all voices) |
| +1 | Phase step bits 15–8 | Stage bits 15–8 (shared) |
| +2 | Phase step bits 23–16 | Step ← `value ‖ staged bits 15–0`; restart this voice's phase |
| +3 | Voice configuration | `value & 0x7F`: bit 6 noise decay, bits 5–4 waveform (square, triangle, saw, noise), bits 3–0 gain |
| +4 | Noise decay rate | `value & 3` |
| +5 to +7 | `0xFF` | None |

**Timer and tick.** Let `t` be the time in microseconds since power-on and
`ms = ⌊t / 1000⌋`. Reading `0xA8` returns `ms[7:0]` and latches `ms[15:8]`,
which `0xA9` returns. Writing `P ≠ 0` to `0xAA` at time `t` sets the next
tick time to `(⌊t / 1000⌋ + P) · 1000`. Each time `t` reaches the next tick
time, *pending* is set and the next tick time grows by `P · 1000`. Writing 0
stops the tick.

The registers control the tone generator, the PCM output, the synthesizer
and the MIDI port. The sound they produce is outside this specification. The
reference simulator has no MIDI device, so nothing is ever received and
bytes sent are discarded.

## 10. Reference timing

Each cycle of §5 takes 1µs. At the end of every cycle the devices advance by
1µs, in this order:

1. **Display controller.** It has a busy counter `b`. *Taking* a byte
   means: if the output queue is not empty, remove its oldest byte,
   process it (§9.2), and set `b ← 1600` for FF (`0x0C`) or `b ← 40` for
   any other byte. Each cycle, if `b = 0` the controller takes a byte.
   Then, if `b > 0`, `b ← b − 1`, and if that makes `b = 0` it takes the
   next byte. So a byte that reaches an idle controller occupies it from
   the cycle it arrives, and the next byte follows as soon as the previous
   one is done.
2. **Flash.** If it is busy, its remaining busy time drops by 1.
3. **Time.** `t ← t + 1`.

Memory reads and writes during a cycle, the timer among them, see the time
`t` at the start of that cycle. So does `interrupt_due()`.

## 11. Reset and power-on

**Reset** (the RESET button) sets every register in §2 to its reset value,
except `WRITE`. It also stops the tick and clears *enable* and *pending*. It
turns off the framebuffer display and sound, and resets the synthesizer:
every step, configuration and the staging register become 0 and every noise
decay rate becomes 1. It does not change:
- `CODE`, `FLASH`, the bytes of `KSTACK` and `USTACK`, `SRAM`, `XRAM` or `FB`;
- the input and output queues, the keypad entry, or the display's contents
  and glyphs;
- the timer;
- an erase or program that the flash has already started, which finishes on
  its own.

**Power-on** does everything reset does, and also:
- reloads `CODE` from flash page 0;
- fills `SRAM`, `XRAM`, `KSTACK` and `USTACK` with unspecified values (zero
  in the simulator unless random contents are requested);
- empties both queues and the keypad entry;
- restores the built-in glyphs and clears the display, and leaves the
  display controller idle (the simulator and the Lean model start it so;
  a real display that needs time after power-on only makes the first
  bytes wait in the output queue);
- clears `FB`;
- restarts the timer at 0;
- sets the tone divisor to 500, the volume to 48 and the PCM sample to 128;
- ends any flash operation.

The flash keeps its contents.

## 12. User mode and protection

### 12.1 Modes

Reset starts the CPU in kernel mode, where everything in §2–§11 applies as
written: programs written for a GP-8 without modes run unchanged in it. User
mode is for programs the kernel starts. In user mode the CPU checks every
fetch and every memory access against the map of §12.2, uses the user stack,
and a fault enters the kernel (§12.3) instead of stopping the machine.

Only these change `MODE`:
- `SYS`, and a fault in user mode, enter kernel mode at `0x0080`;
- interrupt entry enters kernel mode at `0x0008` (§8);
- `RTE` and `RTI`, which only kernel mode may execute, restore the mode
  saved by those entries.

### 12.2 The user-mode map

| Access in user mode | Allowed | Otherwise |
|---|---|---|
| Fetch of an opcode or an operand byte | `CODE` `0x6000`–`0xFFFF` | F08 |
| `LPM` with `PAGE = 0` | `X ‖ Y ≥ 0x6000` | F07 |
| `LPM` with `PAGE` 1–6 (the kernel's file system) | Never | F07 |
| `LPM` with `PAGE = 7` | Always | |
| `SCM` | `X ‖ Y ≥ 0x6000` | F06 |
| `SPM`, `SER`, `HLT`, `RTI`, `RTE`, `GSR`, `SSR` | Never | F09 |
| RAM read (`LDR`, `RDX`, `REA`) | Every cell except the windows of banks 56–63 and 255 | F07 |
| RAM write (`WRI`) | As for reads, except the common cells `0x76`–`0x7F` and the media registers `0xAA` and `0xAB` of bank 127 | F06 |

A RAM access is checked on the cell §3.3 selects: with `BANK = 1`, address
`0x80 + k` is the common cell `k` and is checked as one. `SBK` and `SPG` are
not checked; the access that follows is. An access that fails a check
changes nothing. Everything else, the console instructions among them, is
allowed in user mode.

The map keeps the kernel's code (`0x0000`–`0x5FFF`), its RAM banks, its
private ABI cells, the flash and the tick out of a program's reach, while a
program keeps direct use of the console, the framebuffer and the media
registers it may need.

### 12.3 Entering and leaving the kernel

`SYS n` takes one cycle, in either mode:

```
EPC ← PC                                   -- past the operand
SMODE ← MODE; MODE ← kernel
CAUSE ← 0x80 OR n[6:0]
PC ← 0x0080
```

A fault in user mode, with code `f` (§7), instead of stopping the machine:

```
EPC ← the address of the faulting instruction
FADDR ← the address the failed check concerned: the fetch address (F08),
        X ‖ Y for LPM and SCM, BANK ‖ a for a RAM access, 0 otherwise
CAUSE ← f
SMODE ← user; MODE ← kernel
PC ← 0x0080; S ← FETCH
```

Nothing else changes: as in kernel mode, nothing is popped, pushed or
stored. The entry counts as one instruction. A fault in kernel mode stops
the machine as before.

`RTE` sets `PC ← EPC` and `MODE ← SMODE`; in user mode it faults F09. The
kernel starts a program by setting `EPC` and `SMODE` (with `SSR`) and
executing `RTE`.

So `CAUSE` tells the kernel why it was entered: `0x80` and up is a system
call (`SYS n`), 1–9 a fault. The kernel reads `CAUSE`, `EPC` and `FADDR` with
`GSR`. `SYS` and faults share `SMODE` and `EPC` and interrupts have their own
shadows, so a tick during a system call does not disturb them.
