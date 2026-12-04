; User mode (spec/isa.md section 12): programs that misbehave.
;
; A small kernel starts each program in the table at 0x0400 in user mode.
; Every entry to the kernel at 0x0080 prints one line,
;     CAUSE EPC FADDR X USP
; where X is the program's active accumulator, and starts the next program.
; Each starts with A = B = 0 and SEL = BANK = PAGE = 0, and with the
; address of uret on its stack, so USP = 0002.
        .include "prelude.inc"

.macro PHEX                     ; print X as two hex digits
        ST ARG
        CALL hex
.endm

NEXT    = 0x10                  ; the index of the next program
TICKS   = 0x11                  ; ticks counted at 0x0008
ARG     = 0x12                  ; the byte hex prints
DIG     = 0x13                  ; the nibble nib prints
TABLE   = 0x0400

        .org 0x0000
        J start

; ---- the tick: count it and turn it off; A and B kept ---------------------
        .org 0x0008
tick:   PSH                     ; A (interrupt entry sets SEL = 0)
        SEL
        PSH                     ; B
        INCM TICKS
        LDX 127
        SBK
        LDX 2
        LDY 0xAB
        WRI                     ; enable off, pending cleared
        CLR
        SBK
        POP                     ; B
        SEL
        POP                     ; A
        RTI

start:  LDX 0x5A                ; a mark on the kernel stack
        PSH
        CLR
        ST NEXT
        ST TICKS
        SYS 0x00                ; enter 0x0080 from kernel mode

; ---- the kernel entry -------------------------------------------------------
        .org 0x0080
entry:  PSH                     ; the program's X
        CLR
        SBK
        SPG                     ; BANK = PAGE = 0
        LDY 0                   ; CAUSE
        GSR
        PHEX
        PUTI ' '
        LDY 2                   ; EPC
        GSR
        PHEX
        LDY 1
        GSR
        PHEX
        PUTI ' '
        LDY 4                   ; FADDR
        GSR
        PHEX
        LDY 3
        GSR
        PHEX
        PUTI ' '
        POP                     ; X
        PHEX
        PUTI ' '
        LDY 7                   ; USP
        GSR
        PHEX
        LDY 6
        GSR
        PHEX
        NEWLINE

        LDR NEXT                ; the next program's address: TABLE[2 * NEXT]
        DBL
        SEL
        LDX hi(TABLE)
        LPM                     ; B = low byte
        PSH
        SEL
        INC
        SEL
        LDX hi(TABLE)
        LPM                     ; B = high byte
        BZ done
        LDY 2
        SSR                     ; EPC high
        POP
        LDY 1
        SSR                     ; EPC low
        SEL
        INCM NEXT
        LDX 1
        LDY 5
        SSR                     ; SMODE = user
        CLR
        LDY 6
        SSR
        LDY 7
        SSR                     ; USP = 0
        LDX hi(uret)
        LDY 8
        SSR                     ; push the return address, high byte first
        LDX lo(uret)
        SSR
        LDY 2                   ; programs at 0xC000 get the tick
        GSR
        LDY 0xC0
        EQU
        BZ .go
        LDX 127
        SBK
        LDX 1
        LDY 0xAA
        WRI                     ; every millisecond
        LDY 0xAB
        WRI                     ; enable
        CLR
        SBK
.go:    CLR
        SEL
        CLR
        SEL                     ; A = B = 0
        RTE

; After the last program: the kernel's mark, then what the last program left
; on its stack, then a pop from the empty user stack, which in kernel mode
; stops the machine with F01.
done:   POP                     ; the unused low byte
        POP                     ; the mark
        PHEX
        PUTI ' '
        LDY 8
        GSR
        PHEX
        LDY 8
        GSR
        PHEX
        LDY 8
        GSR
        PHEX
        NEWLINE
        LDY 8
        GSR

; ---- print RAM[ARG] as two hex digits; A and B clobbered, SEL kept ---------
hex:    LDR ARG
        SWN
        ST DIG
        CALL nib
        MOVM DIG, ARG
        CALL nib
        RET

nib:    LDR DIG                 ; output the digit for RAM[DIG]'s low nibble
        LDY 0x0F
        AND
        SEL
        LDX hi(digits)
        LPM
        OUT
        SEL
        RET

        .org 0x0300
digits: .db "0123456789ABCDEF"

; ---- the programs -----------------------------------------------------------
        .org TABLE
        .dw p_low, 0xAFFF, p_wrap
        .dw p_hlt, p_spm, p_ser, p_rti, p_eret, p_gsr, p_ssr, p_bad
        .dw p_scm, p_scm2, p_lpm0, p_lpm1, p_lpm7
        .dw p_abi, p_com, p_bank1, p_b56, p_b63, p_b255, p_b55, p_tickp, p_ticke
        .dw p_pop, p_psh, p_ret, p_call, p_calk, p_calf, p_sys, p_tick, p_last
        .dw 0

        .org 0xB000
uret:   SYS 0x7F                ; where a program's top-level RET returns

p_low:  LDX 0x10                ; jump into the kernel's code: F08
        LDY 0x00
        GTO
p_hlt:  HLT                     ; kernel-only instructions: F09
p_spm:  SPM
p_ser:  SER
p_rti:  RTI
p_eret: RTE
p_gsr:  GSR
p_ssr:  SSR
p_bad:  LDX 0x12                ; an invalid opcode: F04, X kept
        .db 0x42
p_scm:  LDX 0x42                ; write the kernel's code: F06, nothing popped
        PSH
        LDX 0xAF
        LDY 0xFF
        SCM
p_scm2: LDX 0x42                ; write its own area and read it back
        PSH
        LDX 0xC1
        LDY 0x00
        SCM
        LDX 0xC1
        LDY 0x00
        LPM
        SYS 1
p_lpm0: LDX 0x00                ; read the kernel's code: F07
        LDY 0x80
        LPM
p_lpm1: LDX 1                   ; read the file system: F07
        SPG
        LDX 0x12
        LDY 0x34
        LPM
p_lpm7: LDX 7                   ; page 7 is allowed
        SPG
        CLR
        LDY 0
        LPM
        SYS 2
p_abi:  LDX 0x99                ; write a private ABI cell: F06
        LDY 0x76
        WRI
p_com:  LDX 0x99                ; the rest of the common area is allowed
        ST 0x75
        LDR 0x7F
        LDR 0x75
        SYS 3
p_bank1: LDX 1                  ; the ABI cell again, through bank 1: F06
        SBK
        LDX 0x99
        LDY 0xF6
        WRI
p_b56:  LDX 56                  ; the kernel's banks: F07, F06, F07
        SBK
        LDR 0x80
p_b63:  LDX 63
        SBK
        LDY 0xFF
        WRI
p_b255: LDX 255
        SBK
        RDX
p_b55:  LDX 55                  ; another bank is allowed
        SBK
        LDX 0x5A
        ST 0x80
        CLR
        LDR 0x80
        SYS 4
p_tickp: LDX 127                ; the tick's period: F06
        SBK
        CLR
        LDY 0xAA
        WRI
p_ticke: LDX 127                ; its enable may be read, not written
        SBK
        LDR 0xAB
        LDY 0xAB
        WRI
p_pop:  POP                     ; the third POP finds the stack empty: F01
        POP
        POP
p_psh:  PSH                     ; fill the user stack: F02
        J p_psh
p_ret:  RET                     ; return to uret: SYS 0x7F
p_call: LDX hi(p_sub)           ; CAL and RET within the program
        LDY lo(p_sub)
        CAL
        SYS 7                   ; X from p_sub, USP back to 0002
p_sub:  LDX 0x77
        RET
p_calk: LDX 0x10                ; CAL into the kernel's code: F08 at the
        LDY 0x00                ; target, the return address pushed
        CAL
p_calf: PSH                     ; CAL with two bytes left: F02, nothing
        FUL                     ; pushed
        BZ p_calf
        POP
        CAL
p_sys:  SYS 0x85                ; CAUSE = 0x80 OR 5
p_last: LDX 0x42
        PSH
        SYS 6

        .org 0xC000
p_tick: LDR TICKS               ; wait for a tick, which returns here in user
        BZ p_tick               ; mode, so HLT faults: F09
        HLT

        .org 0xFFFF
p_wrap: .db 0x2A                ; LDX, whose operand would be at 0x0000: F08
