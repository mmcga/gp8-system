; block.asm - f_read and f_write. The program reads /n (34 bytes) in
; blocks of 16: 10 00, 10 00, 02 00, then 00 01 (E_EOF only when nothing
; was read). Then the rejected calls: a buffer over the ABI cells and a
; length of 0 (00 0F, E_RANGE), a handle not open (00 09, E_BADF). Then it
; writes "abc" to /w with f_write (00 03) and tries f_write on a reading
; handle (09). The test then shows /w with cat.
        .include "kernel.inc"
        .org APP_START
BUF = $80                       ; bank 0
H   = $C0
P_N = $C2                       ; "/n"
P_W = $C5                       ; "/w"

.macro SHOW                     ; print X and K_B, then a space
        KPUTHEX
        KPUTI ' '
        LD K_B
        KPUTHEX
        KPUTI ' '
.endm

.macro READ at, len
        MOVM K_A, H
        STI K_P, \at
        STI K_B, \len
        KCALL f_read
        SHOW
.endm

main:   BANK 0
        STI P_N, '/'
        STI P_N+1, 'n'
        STI P_N+2, 0
        STI P_W, '/'
        STI P_W+1, 'w'
        STI P_W+2, 0
        STI K_P, P_N
        STI K_A, 0
        KCALL f_open
        MOVM H, K_B
        READ BUF, 16
        READ BUF, 16
        READ BUF, 16
        READ BUF, 16
        KNEWLINE
        READ $68, 16
        READ BUF, 0
        STI K_A, 3
        STI K_P, BUF
        STI K_B, 16
        KCALL f_read
        SHOW
        KNEWLINE
        STI K_P, P_W            ; write "abc" to /w
        STI K_A, 1
        KCALL f_open
        LD K_B
        PSH
        ST K_A
        STI BUF, 'a'
        STI BUF+1, 'b'
        STI BUF+2, 'c'
        STI K_P, BUF
        STI K_B, 3
        KCALL f_write
        SHOW
        POP
        ST K_A
        KCALL f_close
        MOVM K_A, H             ; f_write on the reading handle: E_BADF
        STI K_P, BUF
        STI K_B, 3
        KCALL f_write
        KPUTHEX
        KNEWLINE
        MOVM K_A, H
        KCALL f_close
        CLR
        RET
