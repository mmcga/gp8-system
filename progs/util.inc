; ============================================================================
; util.inc - what the /bin file utilities share: their arguments, and the
; shell's messages for errors, so they report as the shell's own commands do
;
;   CALL u_init          read the arguments; no files open
;   CALL u_need1/u_need2 split them into u_w1 (and u_w2); with too few,
;                        print "argument?" / "2 arguments?" and end
;   J u_check            end; print the message for error K_A, if any.
;                        The exit code is the error
; ============================================================================

ARGS_MAX = 48                   ; the shell's longest line, and its NUL

        .var u_args, ARGS_MAX   ; the argument string
        .var u_info, FI_LEN     ; f_stat information, or a copy buffer
        .cvar u_argp            ; where u_split starts
        .cvar u_p
        .cvar u_w1              ; the first and second argument (0 = none)
        .cvar u_w2
        .cvar u_h1              ; open handles ($FF = none)
        .cvar u_h2
        .cvar u_i
        .cvar u_n
        .cvar u_tp, 2

.macro UPUT base                ; RAM[base + RAM[u_i]] <- X  (X kept)
        PSH
        LD u_i
        ADDI \base
        SEL
        CPY
        SEL
        POP
        WRI
.endm

u_init:
        STI u_h1, $FF
        STI u_h2, $FF
        STI K_P, u_args
        STI K_B, ARGS_MAX
        KCALL k_getargs
        STI u_argp, u_args
        RET

u_skipsp:
        DO
            LDP u_p
            EQI ' '
            BREAKZ
            INCM u_p
        FOREVER
        RET

; split the arguments in place: u_w1, u_w2 (0 = missing)
u_split:
        STI u_w1, 0
        STI u_w2, 0
        MOVM u_p, u_argp
        LDP u_p
        IFZ
            RET
        ENDIF
        MOVM u_w1, u_p
        CALL .word
        CALL u_skipsp
        LDP u_p
        IFZ
            RET
        ENDIF
        MOVM u_w2, u_p
        CALL .word
        RET
.word:                          ; advance to the end of a word, terminate it
        DO
            LDP u_p
            BREAKZ
            EQI ' '
            IFNZ
                CLR
                STP u_p
                INCM u_p
                RET
            ENDIF
            INCM u_p
        FOREVER
        RET

u_need1:
        CALL u_split
        LD u_w1
        IFZ
            KPRINTLN "argument?"
            KEXIT E_INVAL
        ENDIF
        RET

u_need2:
        CALL u_need1
        LD u_w2
        IFZ
            KPRINTLN "2 arguments?"
            KEXIT E_INVAL
        ENDIF
        RET

u_toolong:
        KPRINTLN "too long"
        KEXIT E_NAME

; open u_w1 for reading / writing -> u_h1; errors end the program
u_open1r:
        STI K_A, 0
        J u_open1
u_open1w:
        STI K_A, 1
u_open1:
        MOVM K_P, u_w1
        KCALL f_open
        BNZ u_check
        MOVM u_h1, K_B
        RET

; X = byte from u_h1, K_B = status
u_get1:
        MOVM K_A, u_h1
        KCALL f_getc
        RET

u_closeall:
        LD u_h1
        EQI $FF
        IFZ
            MOVM K_A, u_h1
            KCALL f_close
            STI u_h1, $FF
        ENDIF
        LD u_h2
        EQI $FF
        IFZ
            MOVM K_A, u_h2
            KCALL f_close
            STI u_h2, $FF
        ENDIF
        RET

; a write failed (error K_A).  A file being replaced the kernel has already
; closed, with its old contents kept, so its f_close fails; a new file it
; has left open as far as it was written: close and delete that one, so
; that no partial file is left behind
u_fail1:                        ; the file u_w1
        MOVM u_n, K_A
        MOVM K_A, u_h1
        STI u_h1, $FF
        MOVM K_P, u_w1
        J u_wfail
u_fail2:                        ; the file u_w2
        MOVM u_n, K_A
        MOVM K_A, u_h2
        STI u_h2, $FF
        MOVM K_P, u_w2
u_wfail:                        ; handle K_A of the file K_P
        KCALL f_close
        IFZ
            KCALL f_delete
        ENDIF
        CALL u_closeall
        MOVM K_A, u_n
u_check:
        LD K_A
        IFNZ
            CALL u_perr
        ENDIF
        KCALL k_exit               ; (exit code K_A)

; print the message for error K_A
u_perr:
        LD K_A
        PSH                     ; (kept for the exit code)
        GTI E_IO
        IFNZ
            STI K_A, 0          ; (unknown codes: no message)
        ENDIF
        LD K_A
        DBL
        ADDI lo(u_errtab)       ; table of 17 pointers, no page crossing
        ST u_tp
        LDX hi(u_errtab)
        ST u_tp+1
        LPMP u_tp
        ST K_P
        INC16 u_tp
        LPMP u_tp
        ST K_P+1
        KCALL k_puts
        KNEWLINE
        POP
        ST K_A
        RET

u_e0:   .asciz "ok"
u_e1:   .asciz "end of file"
u_e2:   .asciz "not found"
u_e3:   .asciz "exists"
u_e4:   .asciz "not a directory"
u_e5:   .asciz "is a directory"
u_e6:   .asciz "not empty"
u_e7:   .asciz "no space"
u_e8:   .asciz "bad name"
u_e9:   .asciz "bad handle"
u_e10:  .asciz "busy"
u_e11:  .asciz "invalid"
u_e12:  .asciz "too many open"
u_e13:  .asciz "no file system"
u_e14:  .asciz "not executable"
u_e15:  .asciz "out of range"
u_e16:  .asciz "corrupted file"
        .if lo($) > 256-34       ; (u_perr adds 2 * code to the low byte)
        .align 64
        .endif
u_errtab:
        .dw u_e0, u_e1, u_e2, u_e3, u_e4, u_e5, u_e6, u_e7
        .dw u_e8, u_e9, u_e10, u_e11, u_e12, u_e13, u_e14, u_e15
        .dw u_e16
