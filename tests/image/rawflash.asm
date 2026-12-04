; rawflash.asm - k_fwrite and k_ferase return error codes: each line is X
; after the call:
;   k_fwrite to page 6 (E_RANGE, 0F)
;   k_ferase of page 0 (E_RANGE, 0F)
;   k_ferase of 7:F000 (00)
;   k_fwrite of $5A to 7:F000 (00)
;   k_fwrite of $A5 there, which cannot set the cleared bits (E_IO, 10)
; (the kernel before this returned 1 for the wrong page, and 2 for a byte
; that did not read back: E_EOF and E_NOENT)
        .include "kernel.inc"
        .org APP_START

main:
        STI K_B, 6
        SET16 K_P, $F000
        STI K_A, $5A
        KCALL k_fwrite
        CALL show
        STI K_B, 0
        SET16 K_P, $F000
        KCALL k_ferase
        CALL show
        STI K_B, 7
        SET16 K_P, $F000
        KCALL k_ferase
        CALL show
        STI K_B, 7
        SET16 K_P, $F000
        STI K_A, $5A
        KCALL k_fwrite
        CALL show
        STI K_B, 7
        SET16 K_P, $F000
        STI K_A, $A5
        KCALL k_fwrite
        CALL show
        CLR
        RET

show:   KCALL k_puthex          ; K_A: the call's result
        KNEWLINE
        RET
