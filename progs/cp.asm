; cp.asm - /bin/cp: cp [-f] a b  (b may be a directory; -f: replace an
; existing file)
        .include "kernel.inc"
        .org APP_START
        .cvar c_force
        .cvar c_ch
        .cvar c_prev
        .cvar c_cmd, PATH_MAX+1 ; b/<name of a>
main:
        CALL u_init
        STI c_force, 0
        MOVM u_p, u_argp
        LDP u_p
        EQI '-'
        IFNZ
            INCM u_p
            LDP u_p
            EQI 'f'
            IFNZ
                INCM u_p
                LDP u_p
                EQI ' '
                IFNZ
                    STI c_force, 1
                    CALL u_skipsp
                    MOVM u_argp, u_p
                ENDIF
            ENDIF
        ENDIF
        CALL u_need2
        CALL u_open1r
        MOVM K_P, u_w2          ; into a directory: b/<name of a>
        STI K_N, u_info
        KCALL f_stat
        IFZ
            LD u_info+FI_TYPE
            EQI T_DIR
            IFNZ
                CALL c_join
                MOVM K_P, u_w2
                STI K_N, u_info
                KCALL f_stat
            ENDIF
        ENDIF
        IFZ                     ; (X = 0: the destination exists)
            LD c_force
            IFZ
                STI K_A, E_EXIST
                J u_check
            ENDIF
        ENDIF
        MOVM K_P, u_w2
        STI K_A, 1
        KCALL f_open
        BNZ u_check
        MOVM u_h2, K_B
        DO                      ; 16-byte blocks (one handle switch each)
            STI u_n, 0
            DO
                CALL u_get1
                ST c_ch
                LD K_B
                ST c_prev       ; (the read status)
                BREAKNZ
                LD c_ch
                PSH
                LD u_n
                ADDI u_info
                SEL
                CPY
                SEL
                POP
                WRI
                INCM u_n
                EQI 16
            WHILEZ
            STI u_i, 0
            DO
                LD2 u_i, u_n
                EQU
                BREAKNZ
                MOVM K_A, u_h2
                LD u_i
                ADDI u_info
                RDX
                ST K_B
                KCALL f_putc
                BNZ u_fail2
                INCM u_i
            FOREVER
            LD u_n
            EQI 16
        WHILENZ
        LD c_prev               ; a corrupted source: say so (the copy
        EQI E_IO                ; keeps what could be read)
        IFNZ
            STI K_A, E_IO
            J u_check
        ENDIF
        KEXIT 0

; c_cmd <- u_w2 + "/" + last component of u_w1; u_w2 <- c_cmd
c_join:
        STI u_i, 0
        MOVM u_p, u_w2
        DO
            LDP u_p
            BREAKZ
            ST c_ch
            CALL .put
            INCM u_p
        FOREVER
        STI c_ch, '/'
        CALL .put
        MOVM u_p, u_w1          ; find the last '/' of u_w1
        MOVM u_n, u_w1
        DO
            LDP u_p
            BREAKZ
            EQI '/'
            IFNZ
                LD u_p
                INC
                ST u_n
            ENDIF
            INCM u_p
        FOREVER
        MOVM u_p, u_n
        DO
            LDP u_p
            ST c_ch
            CALL .put
            LD c_ch
            BREAKZ
            INCM u_p
        FOREVER
        STI u_w2, c_cmd
        RET
.put:                           ; c_cmd[u_i++] <- c_ch
        LD u_i
        EQI PATH_MAX+1
        BNZ u_toolong
        LD c_ch
        UPUT c_cmd
        INCM u_i
        RET

        .include "util.inc"
