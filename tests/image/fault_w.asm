; fault_w.asm - writes a private ABI cell, which user mode may not: F06
        .include "kernel.inc"
        .org APP_START
        KPRINTLN "writing K_SAVBANK"
        LDX 1
        ST K_SAVBANK
        KPRINTLN "not reached"
        RET
