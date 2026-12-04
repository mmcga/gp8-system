; bank61.asm - a program selects the shell's bank 61 and asks k_readln to
; write there: refused (E_RANGE), as for any kernel bank
        .include "kernel.inc"
        .org APP_START
        LDX 61
        SBK
        STI K_P, $80
        STI K_P+1, 0
        STI K_B, 10
        KCALL k_readln
        PSH
        CLR
        SBK
        POP
        IFNZ
            KPRINTLN "accepted"
        ELSE
            KPRINTLN "rejected"
        ENDIF
        RET
