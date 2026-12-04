; readbank.asm - a program selects the kernel's bank 63 and asks f_write
; to copy 64 bytes of it to a file: refused (E_RANGE), nothing written
        .include "kernel.inc"
        .org APP_START
        .cvar name, 6
        STI name, '/'
        STI name+1, 'l'
        STI name+2, 'e'
        STI name+3, 'a'
        STI name+4, 'k'
        STI name+5, 0
        STI K_P, name
        STI K_P+1, 0
        STI K_A, 1
        KCALL f_open
        MOVM K_A, K_B           ; the handle
        LDX 63
        SBK
        STI K_P, $80
        STI K_P+1, 0
        STI K_B, 64
        KCALL f_write
        PSH
        CLR
        SBK
        POP
        IFZ
            KPRINTLN "accepted"
        ELSE
            KPRINTLN "rejected"
        ENDIF
        RET
