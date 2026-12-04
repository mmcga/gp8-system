; fault_p.asm - recursion without end: the user stack fills, F02
        .include "kernel.inc"
        .org APP_START
main:   CALL main
