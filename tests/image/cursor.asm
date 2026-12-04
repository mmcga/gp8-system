; cursor.asm - k_edline leaves the cursor as the program set it. The
; program turns a cursor on (ESC C 2), edits a field, and exits; the raw
; output ends with ESC C 2 again, not ESC C 0 (hidden).
        .include "kernel.inc"
        .org APP_START
main:
        BANK 0
        KPUTI ESC
        KPUTI 'C'
        KPUTI 2
        STI K_P, $C0
        STI K_B, 8
        STI K_A, 1              ; a field: no new line after
        KCALL k_edline
        CLR
        RET
