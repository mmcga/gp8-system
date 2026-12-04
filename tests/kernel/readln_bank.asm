; k_readln from the monitor rejects buffers that spec/kernel.md §3.1 rules
; out (issue #2), and still accepts a valid one.
;
; The test types "mon", "r" and the line "ab". Each call prints the length
; it returned and K_B:
;   bank 0, 0xC0..0xC4:     accepted, reads "ab"            -> 02 0D
;   bank 1, 0xEE..0xF1:     the window shows common RAM, so this reaches
;                           0x70-0x71; rejected             -> 00 00
;   bank 63, 0xC0..0xC2:    a kernel bank; rejected         -> 00 00
; and the common bytes 0x6E-0x6F that the bank 1 buffer covers keep their
; markers                                                   -> 11 22

        .include "kernel.inc"
        .org 0
        .incbin "bin/kernel.bin"

.macro SHOW                     ; print the length (K_A) and K_B
        KCALL k_puthex
        LD K_B
        ST K_A
        KCALL k_puthex
.endm

        .org APP_START
        BANK 0
        STI K_P, $C0
        STI K_B, 4
        KCALL k_readln
        SHOW

        STI $6E, $11            ; markers in the common bytes the bank 1
        STI $6F, $22            ; buffer would overwrite
        BANK 1
        STI K_P, $EE
        STI K_B, 3
        KCALL k_readln
        SHOW

        BANK K_BANK
        STI K_P, $C0
        STI K_B, 2
        KCALL k_readln
        BANK 0
        SHOW

        LD $6E
        ST K_A
        KCALL k_puthex
        LD $6F
        ST K_A
        KCALL k_puthex
        KEXIT 0
