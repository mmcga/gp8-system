; page.asm - system calls return with PAGE 0 (spec/kernel.md §3.1). The
; program selects page 5, calls k_uptime, and prints the flash byte at
; 0x0000 of the page that is then selected; then the same around k_edline.
; With PAGE 0 both print the kernel's first byte, not FF from page 5.
        .include "kernel.inc"
        .org APP_START
main:
        BANK 0
        LDX 5
        SPG
        CALL k_uptime
        CLR                     ; X:Y = 0x0000
        LDY 0
        LPM
        KPUTHEX
        KNEWLINE
        LDX 5
        SPG
        STI K_P, $C0
        STI K_B, 8
        STI K_A, 1              ; a field
        CALL k_edline
        CLR
        LDY 0
        LPM
        KPUTHEX
        KNEWLINE
        CLR
        RET
