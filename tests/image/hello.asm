; hello.asm - a small program for the image tests, installed in /bin or
; placed at APP_START
        .include "kernel.inc"
        .org APP_START
main:
        KPRINTLN "hello from the disk"
        KPRINT "2+3="
        LDX 2
        LDY 3
        ADD
        KPUTDEC
        KNEWLINE
        CLR                     ; exit code 0
        RET
