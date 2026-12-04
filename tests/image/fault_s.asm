; fault_s.asm - a system call that does not exist: the program ends with
; F00, the report pointing at the SYS, with the call's number as ADDR
        .include "kernel.inc"
        .org APP_START
        NOP
        SYS $7F
        RET
