; Segments: separate location counters and __code_end.
        .seg code
start:  NOP
        .seg data, $1000
        .db 1, 2, 3
        .seg code
        NOP
        .seg data2, $2000
        .db 4
        .dw __code_end
