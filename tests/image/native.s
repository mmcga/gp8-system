; native.s - the part of the assembly language that the GP-8's own
; assembler and the host assembler share, where both must produce the same
; bytes: instructions, labels, symbols, expressions and data directives.
; (The native assembler's pseudo-instructions have fixed sizes of their
; own, so they are not used here.)
        .org $B000
start:  NOP
        LDX 5
        LDY $10
        LDR lo(data)
        SEL
        ADD
        XCH
        LDX hi(data)
        LDY lo(end - start)
        JNZ
        ROL
        ROR
        SHR
        PSH
        POP
        SYS $45
        RTE
        GSR
        SSR
        HLT
N = 3 + 4
M = (N | 8) & $0F
P = N - 10
data:   .db 1, 2, N, M, 'A', 0x2A
        .db lo(P), hi(P), -N, -(1)
        .dw $1234, data, end, start + 1
        .ascii "hi"
        .asciz "there"
        .fill 3, $EE
        .fill 2
here:   .dw $
        .db lo(here), hi($)
end:    .db 0
