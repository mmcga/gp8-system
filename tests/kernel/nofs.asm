; f_getc and f_gets report a missing file system in K_B, where they report
; every status (spec/kernel.md §3.3), with X = K_A = 0.
;
; Flash page 1 holds a byte that is neither erased flash nor a GPFS table,
; so there is no file system. The test types "mon" and "r"; the program
; prints X and K_B after f_getc and after f_gets: 00 0D twice (E_NOFS).

        .include "kernel.inc"
        .org 0
        .incbin "bin/kernel.bin"

        .org APP_START
        BANK 0
        STI K_A, 0
        STI K_B, $77
        CALL f_getc
        ST $C8                  ; X (CALL itself uses X)
        CALL show
        STI K_A, 0
        STI K_P, $C0
        STI K_B, 8
        CALL f_gets
        ST $C8
        CALL show
        HLT

show:   LD K_B                  ; print X (saved at $C8) and K_B
        ST K_N
        LD $C8
        KPUTHEX
        KPUTI ' '
        LD K_N
        KPUTHEX
        KNEWLINE
        RET

        .org $10000             ; sector 16: not erased, not "GPFS"
        .db 0
