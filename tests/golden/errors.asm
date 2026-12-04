; Every statement is assembled, so all of these errors are reported.
        NOP
        LDX 300
        .db unknown_sym
        .db 1, 2
        .error "custom failure"
        .pool full              ; a pool's .var stays in its window
        .var fills, 128
        .var spills
        .pool main
