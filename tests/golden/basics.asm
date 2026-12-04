; basics: labels, assignments, data directives, expressions, .org
        .org $0
start:  NOP
        .db 1, 2, $FF, 'A'
        .dw $1234, -1
        .ascii "hi"
        .asciz "x"
        .fill 3, $AA
        .db 0
        .align 8, $EE
COUNT   = 5
NUM     .equ 7
        .db COUNT + NUM * 2, lo($1234), hi($1234)
        .db (1 << 4) | 3, -1 & $FF, 10 / 3, -7 >> 1
        .db 'A' + 1, ~0 & $FF, 1 || 0, 1 && 0, 5 == 5, 5 != 5
lbl:    HLT
