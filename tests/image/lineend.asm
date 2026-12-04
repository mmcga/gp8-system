; lineend.asm - K_B after a line ended by LF (issue #6). k_readln reports
; CR and k_edline CR or ESC (spec/kernel.md §3.2, §3.3), whichever line end
; was typed. The test runs this program from the shell and types "ab" LF,
; "cd" LF and "ef" CR; it prints K_B after each call: 0D, 0D, 0D.
        .include "kernel.inc"
        .org APP_START
main:
        BANK 0
        STI K_P, $C0            ; k_readln, a line ended by LF
        STI K_B, 8
        KCALL k_readln
        LD K_B
        KPUTHEX
        KNEWLINE
        STI K_P, $C0            ; k_edline as a field, ended by LF
        STI K_B, 8
        STI K_A, 1
        KCALL k_edline
        LD K_B
        KPUTHEX
        KNEWLINE
        STI K_P, $C0            ; k_readln, a line ended by CR
        STI K_B, 8
        KCALL k_readln
        LD K_B
        KPUTHEX
        KNEWLINE
        CLR
        RET
