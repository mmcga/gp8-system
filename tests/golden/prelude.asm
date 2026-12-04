; A sample of the standard prelude macros.
start:  STI $10, 42
        LD $10
        CALL start
        J start
        BZ start
        CLRY
        .db $
