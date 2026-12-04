; count.asm - a program that changes its own code: it adds 1 to a byte of
; its code RAM (SCM) and prints it. k_exec does not copy a program again
; when it runs the same file entry as last time (spec/kernel.md §4), so a
; second run prints 02; after the monitor, which forgets the loaded
; program, it is copied again and prints 01.
        .include "kernel.inc"
        .org APP_START
main:
        LDY lo(count)
        LDX hi(count)
        LPM                     ; X <- the counter, from the code RAM
        INC
        PSH
        LDY lo(count)
        LDX hi(count)
        SCM                     ; code RAM <- the counter + 1
        LDY lo(count)
        LDX hi(count)
        LPM
        KPUTHEX
        KNEWLINE
        CLR
        RET
count:  .db 0
