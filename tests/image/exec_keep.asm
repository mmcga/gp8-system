; exec_keep.asm - a k_exec that fails leaves the caller's RAM as it was:
; the common bytes $00-$03 are set, /bin/big (its second sector damaged by
; the test) is refused with E_IO, and the program prints X and the four
; bytes. (The kernel before this kept its exec variables at $00-$03.)
        .include "kernel.inc"
        .org APP_START

PATH = $C0                      ; "/bin/big"

main:
        BANK 0
        STI 0, $A0
        STI 1, $A1
        STI 2, $A2
        STI 3, $A3
        STI PATH, '/'
        STI PATH+1, 'b'
        STI PATH+2, 'i'
        STI PATH+3, 'n'
        STI PATH+4, '/'
        STI PATH+5, 'b'
        STI PATH+6, 'i'
        STI PATH+7, 'g'
        STI PATH+8, 0
        STI K_P, PATH
        STI K_P+1, 0
        STI K_N, 0
        STI K_N+1, 0
        KCALL k_exec
        KPUTHEX
        KPUTI ':'
        STI $C9, 0
        DO
            KPUTI ' '
            LD $C9
            LDIND
            KPUTHEX
            INCM $C9
            EQI 4
        WHILEZ
        KNEWLINE
        CLR
        RET
