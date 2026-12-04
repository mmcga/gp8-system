; handles.asm - f_getc and f_gets with handles they cannot read: each
; prints X and K_B, the status (spec/kernel.md §3.3), with X = 0:
;   f_getc, handle 3 (not open)
;   f_getc, handle 9 (no such handle)
;   f_getc, a handle open for writing
;   f_gets, handle 3 (not open)
;   f_gets, a handle open for writing
        .include "kernel.inc"
        .org APP_START

PATH = $C0                      ; "/w"
SAVE = $C8                      ; X after the call
WH   = $C9                      ; the write handle

main:
        BANK 0
        STI PATH, '/'
        STI PATH+1, 'w'
        STI PATH+2, 0
        STI K_P, PATH
        STI K_A, 1              ; open /w for writing
        KCALL f_open
        MOVM WH, K_B
        STI K_A, 3
        KCALL f_getc
        ST SAVE
        CALL show
        STI K_A, 9
        KCALL f_getc
        ST SAVE
        CALL show
        MOVM K_A, WH
        KCALL f_getc
        ST SAVE
        CALL show
        STI K_A, 3
        STI K_P, $D0
        STI K_B, 8
        KCALL f_gets
        ST SAVE
        CALL show
        MOVM K_A, WH
        STI K_P, $D0
        STI K_B, 8
        KCALL f_gets
        ST SAVE
        CALL show
        MOVM K_A, WH
        KCALL f_close
        CLR
        RET

show:   LD K_B                  ; print X (saved) and K_B
        ST K_N
        LD SAVE
        KPUTHEX
        KPUTI ' '
        LD K_N
        KPUTHEX
        KNEWLINE
        RET
