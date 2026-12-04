; ============================================================================
; prelude.inc - standard macros for the GP-8, auto-included by gp8asm
; ============================================================================
;
; Conventions used by every macro in this file
;   X  = the active accumulator, Y = the inactive one.
;   Every macro leaves SEL exactly as it found it (SEL toggles come in pairs),
;   so "X" means the same register before and after a macro.
;   The header of each macro lists what it clobbers and its size in bytes.
;   "A,B" means both accumulators are destroyed.
;
; Hardware used here beyond the original ISA:
;   LDX n / LDY n   load the active / inactive accumulator (LDX = old LDI)
;   JZ / JNZ        if X=0 / X<>0:  PC <- PC + signed Y   (X is not changed)
;   SPL             X <- DEPTH
;   INP / OUT       wait until a byte is available / there is room
;
; Library packages (.import stdlib, stdio, ...) allocate RAM with .var.
; ============================================================================

OP_LDX  = $2A
OP_CLR  = $04
BEL     = $07             ; display control bytes (see the LCD section)
BS      = $08
TAB     = $09
LF      = $0A
FF      = $0C
CR      = $0D
ESC     = $1B


; ---------------------------------------------------------------------------
; Register moves and immediates
; ---------------------------------------------------------------------------

.macro CLRY             ; Y <- 0.  X kept.                           [2]
        LDY 0
.endm

.macro PSHY             ; push Y.  X kept.                           [3]
        SEL
        PSH
        SEL
.endm

.macro POPY             ; Y <- pop.  X kept.                         [3]
        SEL
        POP
        SEL
.endm

.macro LD addr          ; X <- RAM[addr].  Y kept.  (= LDR)        [2]
        LDR \addr
.endm

.macro ST addr          ; RAM[addr] <- X.  X kept, Y <- addr.        [3]
        LDY \addr
        WRI
.endm

.macro LD2 a, b          ; X <- RAM[a], Y <- RAM[b].                [6]
        SEL
        LDR \b
        SEL
        LDR \a
.endm

.macro MOVM dst, src    ; RAM[dst] <- RAM[src].  X <- value, Y <- dst. [5]
        LDR \src
        ST \dst
.endm

.macro INCM addr        ; RAM[addr]++.  X <- new value, Y <- addr.   [4]
        LDY \addr
        REA
        INC
        WRI
.endm

.macro DECM addr        ; RAM[addr]--.  X <- new value, Y <- addr.   [4]
        LDY \addr
        REA
        DEC
        WRI
.endm

.macro LDP ptr          ; X <- RAM[RAM[ptr]].  Y kept.               [3]
        LDR \ptr
        RDX
.endm

.macro STP ptr          ; RAM[RAM[ptr]] <- X.  X kept, Y <- RAM[ptr]. [6]
        SEL
        LDR \ptr
        SEL
        WRI
.endm

.macro SLTI v           ; X <- (X < v) signed.  Y <- v^$80.         [6]
        XORI $80
        LTI ((\v) ^ $80) & $FF
.endm

.macro SGTI v           ; X <- (X > v) signed.  Y <- old X^$80.     [7]
        XORI $80
        GTI ((\v) ^ $80) & $FF
.endm

.macro STI addr, v      ; RAM[addr] <- v.  X <- v, Y <- addr.        [5]
        LDX \v
        ST \addr
.endm

.macro LDIND            ; X <- RAM[X].  Y kept.  (= RDX)            [1]
        RDX
.endm

.macro ADDI v           ; X <- X + v.  Y <- v.                       [3]
        LDY \v
        ADD
.endm

.macro SUBI v           ; X <- X - v.  Y <- v.                       [3]
        LDY \v
        SUB
.endm

.macro ANDI v           ; X <- X AND v.  Y <- v.                     [3]
        LDY \v
        AND
.endm

.macro ORI v            ; X <- X OR v.  Y <- v.                      [3]
        LDY \v
        BOR
.endm

.macro XORI v           ; X <- X XOR v.  Y <- v.                     [3]
        LDY \v
        XOR
.endm

.macro NEG              ; X <- -X (two's complement).                [2]
        NOT
        INC
.endm

; ---------------------------------------------------------------------------
; Booleans (results are 0 or 1, like the hardware compare instructions)
; ---------------------------------------------------------------------------

.macro NOTB             ; X <- 1-X for a boolean X.  Y kept.         [2]
        INC
        BTS
.endm

.macro ISZ              ; X <- (X = 0).  Y <- 0.                     [3]
        LDY 0
        EQU
.endm

.macro ISNZ             ; X <- (X <> 0).  Y kept.                    [5]
        SKZ             ; X=0: skip the LDX opcode, $04 runs as CLR
        .db OP_LDX, 4   ; X<>0: LDX 4
        SHR
        SHR             ; 4 -> 1, 0 -> 0
.endm

.macro EQI v            ; X <- (X = v).  Y <- v.                     [3]
        LDY \v
        EQU
.endm

.macro NEI v            ; X <- (X <> v).  Y <- v.                    [5]
        EQI \v
        NOTB
.endm

.macro LTI v            ; X <- (X < v) unsigned.  Y <- v.            [3]
        LDY \v
        LTU
.endm

.macro GEI v            ; X <- (X >= v).  Y <- v.                    [5]
        LTI \v
        NOTB
.endm

.macro GTI v            ; X <- (X > v).  Y <- old X.                 [4]
        LDY \v
        XCH             ; X <- v, Y <- old X
        LTU             ; v < old X
.endm

.macro LEI v            ; X <- (X <= v).  Y <- old X.                [6]
        GTI \v
        NOTB
.endm

; ---------------------------------------------------------------------------
; Jumps.  All relative jumps are relative to the byte after the JMP/JZ/JNZ,
; range -128..+127.  No suffix = the assembler picks short or long.
; ---------------------------------------------------------------------------

.macro JR target        ; short jump.  X clobbered, Y kept.          [3]
        LDX (\target) - %%n
        JMP
%%n:
    .if ((\target) - %%n) < -128 || ((\target) - %%n) > 127
        .error "JR: target out of range (use JP or J)"
    .endif
.endm

.macro JP target        ; far jump anywhere.  A,B clobbered.         [5]
        LDY lo(\target)
        LDX hi(\target)
        GTO
.endm

.macro J target         ; JR when in range, otherwise JP             [3/5]
    .if ((\target) - ($ + 3)) >= -128 && ((\target) - ($ + 3)) <= 127
        JR \target
    .else
        JP \target
    .endif
.endm

; Conditional branches test X and leave X unchanged.
.macro BZS target       ; short branch if X=0.  X kept, Y clobbered. [3]
        LDY (\target) - %%n
        JZ
%%n:
    .if ((\target) - %%n) < -128 || ((\target) - %%n) > 127
        .error "BZS: target out of range (use BZL or BZ)"
    .endif
.endm

.macro BNZS target      ; short branch if X<>0.  X kept, Y clobbered. [3]
        LDY (\target) - %%n
        JNZ
%%n:
    .if ((\target) - %%n) < -128 || ((\target) - %%n) > 127
        .error "BNZS: target out of range (use BNZL or BNZ)"
    .endif
.endm

; Branches that keep Y (the SKIP4 trick + JMP on X).  X clobbered, short only.
.macro BZK target       ; short branch if X=0, Y kept.               [8]
        SKIP4NZ
        LDX (\target) - %%n
        JMP
%%n:    NOP
    .if ((\target) - %%n) < -128 || ((\target) - %%n) > 127
        .error "BZK: target out of range"
    .endif
.endm

.macro BNZK target      ; short branch if X<>0, Y kept.              [8]
        SKIP4Z
        LDX (\target) - %%n
        JMP
%%n:    NOP
    .if ((\target) - %%n) < -128 || ((\target) - %%n) > 127
        .error "BNZK: target out of range"
    .endif
.endm

.macro ZAPX             ; RAM[X] <- 0.  X kept, Y clobbered.         [4]
        SEL
        CLR
        WRI
        SEL
.endm

.macro DEC16 addr       ; RAM16[addr]--.  A,B clobbered.
        DECM \addr
        EQI $FF
        BZS %%done
        DECM (\addr) + 1
%%done:
.endm

.macro BZL target       ; far branch if X=0.  Not taken: X kept, Y      [8]
        BNZS %%skip     ; clobbered.  Taken: A,B clobbered.
        JP \target
%%skip:
.endm

.macro BNZL target      ; far branch if X<>0 (same clobbers as BZL)     [8]
        BZS %%skip
        JP \target
%%skip:
.endm

.macro BZ target        ; BZS if in range, else BZL                   [3/8]
    .if ((\target) - ($ + 3)) >= -128 && ((\target) - ($ + 3)) <= 127
        BZS \target
    .else
        BZL \target
    .endif
.endm

.macro BNZ target       ; BNZS if in range, else BNZL                 [3/8]
    .if ((\target) - ($ + 3)) >= -128 && ((\target) - ($ + 3)) <= 127
        BNZS \target
    .else
        BNZL \target
    .endif
.endm

; compare X with an immediate and branch (X becomes the 0/1 result)
.macro JEQ v, target
        EQI \v
        BNZ \target
.endm
.macro JNE v, target
        EQI \v
        BZ \target
.endm
.macro JLT v, target    ; unsigned X < v
        LTI \v
        BNZ \target
.endm
.macro JGE v, target    ; unsigned X >= v
        LTI \v
        BZ \target
.endm
.macro JGT v, target    ; unsigned X > v
        GTI \v
        BNZ \target
.endm
.macro JLE v, target    ; unsigned X <= v
        GTI \v
        BZ \target
.endm

; "Skip the next 4 bytes" without touching Y (mostly superseded by JZ/JNZ).
; The byte after SKZ/SKN is the LDX opcode and its operand $04 is also the
; opcode of CLR: not skipped -> "LDX 4", skipped -> "CLR"; JMP moves 4 or 0.
.macro SKIP4NZ          ; X<>0: skip next 4 bytes. X <- 4 (skip) or 0. [4]
        SKZ
        .db OP_LDX, OP_CLR
        JMP
.endm

.macro SKIP4Z           ; X=0: skip next 4 bytes.  X <- 4 (skip) or 0. [4]
        SKN
        .db OP_LDX, OP_CLR
        JMP
.endm

; ---------------------------------------------------------------------------
; Subroutines.  CALL is software: it pushes the return address on the data
; stack (high byte first, so the low byte is on top) and jumps.  RET is the
; hardware pair PLL/PPC and preserves A and B, so routines can return
; results in the accumulators.  CALL itself clobbers X (and Y too when the
; target is out of JR range), so pass arguments in RAM or on the stack.
; ---------------------------------------------------------------------------

.macro CALL target      ; X clobbered (A,B if far), 2 stack bytes.   [7/9]
        LDX hi(%%ret)
        PSH
        LDX lo(%%ret)
        PSH
        J \target
%%ret:
.endm

.macro CALLV var        ; call the routine whose address is in       [14]
        LDX hi(%%ret)   ; RAM16[var].  A,B clobbered.
        PSH
        LDX lo(%%ret)
        PSH
        LD \var
        PSH
        LD (\var)+1
        POPY
        GTO
%%ret:
.endm

.macro RET              ; return via the stack.  A,B kept!           [2]
        PLL             ; latch <- low byte
        PPC             ; PC <- high byte : latch
.endm

; A routine that wants to use the stack for arguments/results can first
; move its return address into two RAM bytes and return through them.
.macro SAVERET slot     ; pop return address to RAM[slot],[slot+1]   [8]
        LDY \slot
        POP             ; low byte
        WRI
        LDY (\slot) + 1
        POP             ; high byte
        WRI
.endm

.macro RETFROM slot     ; return via RAM[slot..slot+1].  A,B clobbered. [11]
        LD \slot        ; X <- low byte
        PSH
        LD (\slot) + 1  ; X <- high byte
        POPY            ; Y <- low byte
        GTO
.endm

; ---------------------------------------------------------------------------
; Stack helpers
; ---------------------------------------------------------------------------

.macro PUSHI v          ; push constant.  X <- v.                    [3]
        LDX \v
        PSH
.endm

.macro DROP             ; discard top of stack.  X clobbered.        [1]
        POP
.endm

.macro DUP              ; duplicate top of stack into X and stack.   [2]
        PEK
        PSH
.endm

; ---------------------------------------------------------------------------
; Loops and 16-bit helpers on scratch RAM
; ---------------------------------------------------------------------------

.macro DJNZ addr, target ; RAM[addr]--, loop while non-zero.
        DECM \addr      ; X = new count afterwards, Y clobbered
        BNZ \target
.endm

.macro INC16 addr       ; RAM16[addr]++ (little-endian).  A,B clobbered.
        INCM \addr
        BNZS %%done
        INCM (\addr) + 1
%%done:
.endm

.macro SET16 addr, value ; RAM16[addr] <- constant.  A,B clobbered.  [10]
        STI \addr, lo(\value)
        STI (\addr) + 1, hi(\value)
.endm

.macro LPMP addr        ; X <- ROM[RAM16[addr]].  Y clobbered.        [5]
        SEL
        LDR \addr
        SEL
        LDR (\addr) + 1
        LPM
.endm

.macro LPMI address     ; X <- ROM[address] (constant).  Y clobbered. [5]
        LDY lo(\address)
        LDX hi(\address)
        LPM
.endm

; ---------------------------------------------------------------------------
; I/O.  INP and OUT wait in hardware, so plain INP / OUT are enough.
; IEM / OFU still allow non-blocking polling.
; ---------------------------------------------------------------------------

.macro PUTI c           ; output constant c.  X <- c.                [3]
        LDX \c
        OUT
.endm

.macro NEWLINE
        PUTI LF
.endm

.macro CLS
        PUTI FF
.endm

.macro AT row, col      ; display cursor position (clamped to the LCD). X. [12]
        PUTI ESC
        PUTI 'Y'
        PUTI \row
        PUTI \col
.endm

.macro CURSOR flags=1   ; 12864: show=1, blink=2, inverse block=4. X. [9]
        .assert (\flags) >= 0 && (\flags) <= 7, "CURSOR flags must be 0..7"
        PUTI ESC
        PUTI 'C'
        PUTI \flags
.endm

.macro CLREOL           ; clear from the cursor to the end of the line. X. [6]
        PUTI ESC
        PUTI 'K'
.endm

.macro BELL             ; visual bell: the display blanks for 100 ms.  X. [3]
        PUTI BEL
.endm

; The following need lib/stdio.asm to be included somewhere in the program.

.macro PRINT str        ; print an inline string.  A,B clobbered.
        CALL putsi
        .asciz \str
.endm

; Define display character code ($01-$1F symbols, $7F, $80-$A0) from eight
; 5-bit rows, top first (bit 4 = leftmost pixel).  A,B clobbered.  [7-9 + 9]
.macro DEFCHAR code, r0, r1, r2, r3, r4, r5, r6, r7
        CALL defchari
        .db \code, \r0, \r1, \r2, \r3, \r4, \r5, \r6, \r7
.endm

.macro PRINTLN str
        CALL putsi
        .ascii \str
        .db LF, 0
.endm

.macro PUTHEX           ; print X as two hex digits.  A,B clobbered.
        PSH
        CALL puthex
.endm

.macro PUTDEC           ; print X as unsigned decimal.  A,B clobbered.
        PSH
        CALL putdec
.endm

.macro LOOKUP16 table     ; X <- table[X] for X < 16; table .align 16. [9]
        LDY lo(\table)  ; Y clobbered
        BOR
        SEL
        LDX hi(\table)
        LPM
        SEL
        CPY
.endm

.macro HEXDIGIT         ; X (0-15) -> ASCII '0'-'9','A'-'F'.  Y clobbered. [9]
        LOOKUP16 hexdigits
.endm

; Non-local exit ("try/throw") using SPL/SPH:
;   CATCH var   remember the current stack depth (2 bytes at var)
;   UNWIND var  pop everything pushed since CATCH (X clobbered)
; A routine does CATCH on entry; any code it calls can jump to a common
; exit that does UNWIND + RET, returning straight to the routine's caller.
.macro CATCH var         ; RAM16[var] <- DEPTH (13 bits)
        SPL
        ST \var
        SPH
        ST (\var)+1
.endm

.macro UNWIND var       ; pop until DEPTH = RAM16[var]  (X clobbered)
        DO
            SPL
            PSH
            LD \var
            POPY
            EQU                 ; low byte (read before the PSH)
            IFNZ
                SPH
                PSH
                LD (\var)+1
                POPY
                EQU
                BREAKNZ
            ENDIF
            POP
        FOREVER
.endm

.macro BANK v           ; BANK <- v: window $80-$FF shows SRAM block v^1
        LDX \v          ; (X clobbered)
        SBK
.endm
