; Scratch RAM: .var, .cvar, .reserve, .rorg, .pool and .banks.
        .cvar common1
        .var a, 2
        .var b
        .reserve $F0, 2
        .var c
        .rorg $90
        .var d
        .pool aux
        .var e, 4
        .pool main
        .var f
        .banks bankgrp, 3
        .db lo(a), lo(b), lo(c), lo(d), lo(e), lo(f)
        .dw a, b, c, d, e, f
        .db BANK_aux, bankgrp
