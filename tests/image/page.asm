; page.asm - system calls return with PAGE 0 (spec/kernel.md §3.1). The
; program selects page 7, calls k_uptime, and prints the flash byte at
; main of the page that is then selected; then the same around k_edline.
; With PAGE 0 both print main's first byte, 2A (LDX), not FF from page 7.
        .include "kernel.inc"
        .org APP_START
main:
        BANK 0
        LDX 7
        SPG
        KCALL k_uptime
        LDX hi(main)
        LDY lo(main)
        LPM
        KPUTHEX
        KNEWLINE
        LDX 7
        SPG
        STI K_P, $C0
        STI K_B, 8
        STI K_A, 1              ; a field
        KCALL k_edline
        LDX hi(main)
        LDY lo(main)
        LPM
        KPUTHEX
        KNEWLINE
        CLR
        RET
