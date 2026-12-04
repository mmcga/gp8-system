; recv.asm - /bin/recv: recv f  (raw text until ESC; CR and CR LF become LF)
        .include "kernel.inc"
        .org APP_START
main:
        .cvar r_off, 2
        .cvar r_prev
        .cvar r_ch
        CALL u_init
        CALL u_need1
        CALL u_open1w
        KPRINTLN "send; ESC ends"
        STI r_off, 0
        STI r_off+1, 0
        STI r_prev, 0
        STI u_n, 0              ; an error: the rest is read, not written
        DO
            KCALL k_getc
            ST r_ch
            EQI ESC
            BREAKNZ
            LD r_ch
            EQI LF
            IFNZ                ; LF right after CR: already written
                LD r_prev
                EQI CR
                IFNZ
                    STI r_prev, LF
                    J .next
                ENDIF
            ENDIF
            MOVM r_prev, r_ch
            EQI CR
            IFNZ
                STI r_ch, LF
            ENDIF
            LD u_n
            BNZ .next
            MOVM K_A, u_h1
            MOVM K_B, r_ch
            KCALL f_putc
            ST u_n
            BNZ .next
            INC16 r_off
.next:
        FOREVER
        MOVM K_N, r_off
        MOVM K_N+1, r_off+1
        KCALL k_putdec16
        KPRINTLN " bytes"
        MOVM K_A, u_n
        BNZ u_fail1
        KEXIT 0
        .include "util.inc"
