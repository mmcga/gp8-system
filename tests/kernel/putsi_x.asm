; k_putsi returns X = K_A, as the print calls do (spec/kernel.md §3.1;
; issue #8).
;
; The test types "mon" and "r". The program sets K_A, prints an inline
; string with k_putsi, and prints the X that came back: 55.

        .include "kernel.inc"
        .org 0
        .incbin "bin/kernel.bin"

        .org APP_START
        BANK 0
        STI K_A, $55
        KCALL k_putsi
        .asciz "ab "
        ST K_A                  ; print X
        KCALL k_puthex           ; expect 55
        KEXIT 0
