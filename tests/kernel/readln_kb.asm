; k_readln from the monitor sets K_B as spec/kernel.md §3.2 says: CR after a
; line is read, 0 after a rejected buffer (issue #1).
;
; The image is the kernel with this program in the application area. The
; test types "mon" (enter the monitor), "r" (run 0x6000) and then the line
; "ab"; the program prints K_B after each call and halts.

        .include "kernel.inc"
        .org 0
        .incbin "bin/kernel.bin"

        .org APP_START
        BANK 0
        STI K_P, $C0            ; a buffer in this program's window
        STI K_B, 4
        KCALL k_readln
        LD K_B
        ST K_A
        KCALL k_puthex           ; expect 0D (CR)
        STI K_P, $6E            ; $6E..$73 reaches the ABI cells: rejected
        STI K_B, 5
        KCALL k_readln
        LD K_B
        ST K_A
        KCALL k_puthex           ; expect 00
        KEXIT 0
