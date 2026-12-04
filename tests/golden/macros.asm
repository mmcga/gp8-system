; Macros: parameters, defaults, \@, %%local labels, $ and .rept.
        .macro PUSH2 a, b=9
        LDX \a
        PSH
        LDX \b
        PSH
        .endm

        .macro TWICE x
%%loop:
        LDX \x
        .if \@ > 0
        NOP
        .endif
        .endm

start:  PUSH2 3
        PUSH2 4, 5
        TWICE 1
        TWICE 2
        .rept 3
        NOP
        .endr
        .db $
