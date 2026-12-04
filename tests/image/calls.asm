; calls.asm - every system call that returns keeps the caller's BANK and
; SEL and returns with PAGE 0 (spec/kernel.md §3.1).
;
; Before each call the program selects bank 5, page 7 and SEL 1; its
; strings and buffers are in bank 5's window. After the call it reads back
; BANK, SEL and the flash byte at main (0x2E, SPL, in page 0; erased in
; page 7), and prints the call's address with a letter for each it got
; wrong: B (BANK), S (SEL), P (PAGE), D (stack depth).
; k_exit and k_exec do not return and are not called.
;
; Input, typed after "ca": "x" (k_getc), "ab" CR (k_readln), "cd" CR
; (k_edline). The printing calls print "00", "0" and "0"; the last line is
; "done".
        .include "kernel.inc"
        .org APP_START

BUF   = $D0                     ; bank 5: line buffers, 16 bytes
INFO  = $E0                     ; bank 5: f_stat / f_readdir info, 17 bytes
P_T   = $C0                     ; bank 5: "/t"
P_U   = $C4                     ; "/u"
P_D   = $C8                     ; "/d"
P_R   = $CC                     ; "/"
; bank 0
FH    = $C0                     ; a file handle
R_ID  = $C2                     ; the call (2 bytes)
R_BK  = $C4                     ; BANK, SEL and the byte read back
R_SL  = $C5
R_PG  = $C6
R_SP  = $C7                     ; the stack depth (low byte) after the call
R_BASE = $C8                    ; ... and before it

.macro PRE                      ; bank 5, page 7, SEL 1 (SEL is 0 here)
        LDX 5
        SBK
        LDX 7
        SPG
        SEL
.endm

.macro POST call                ; read back, then bank 0, page 0, SEL 0
        SPL                     ; the depth, before anything is pushed
        PSH
        GBK
        PSH
        CLR                     ; X <- A: 1 with SEL 1
        LDY 1
        LDA
        PSH
        LDX hi(main)            ; the byte at main in the current page
        LDY lo(main)
        LPM
        PSH
        CLR                     ; SEL 0
        LDY 1
        LDA
        SKZ
        SEL
        CLR
        SPG
        SBK
        POP
        ST R_PG
        POP
        ST R_SL
        POP
        ST R_BK
        POP
        ST R_SP
        STI R_ID, lo(\call)
        STI R_ID+1, hi(\call)
        CALL check
.endm

.macro PATH at, c               ; a one-letter path "/c" in bank 5
        STI \at, '/'
        STI (\at)+1, \c
        STI (\at)+2, 0
.endm

main:
        SPL
        ST R_BASE
        BANK 5
        PATH P_T, 't'
        PATH P_U, 'u'
        PATH P_D, 'd'
        STI P_R, '/'
        STI P_R+1, 0
        BANK 0

        ; ---- core calls
        PRE
        STI K_A, 0              ; (NUL: prints nothing)
        KCALL k_putc
        POST k_putc
        PRE
        KCALL k_getc
        POST k_getc
        PRE
        KCALL k_kbhit
        POST k_kbhit
        PRE
        SET16 K_P, empty
        KCALL k_puts
        POST k_puts
        PRE
        KCALL k_putsi
        .asciz ""
        POST k_putsi
        PRE
        STI K_A, 0
        KCALL k_puthex
        POST k_puthex
        PRE
        STI K_A, 0
        KCALL k_putdec
        POST k_putdec
        PRE
        SET16 K_N, 0
        KCALL k_putdec16
        POST k_putdec16
        PRE
        STI K_P, BUF
        STI K_B, 8
        KCALL k_readln
        POST k_readln
        PRE
        STI K_B, 7
        SET16 K_P, $F000
        KCALL k_fread
        POST k_fread
        PRE
        STI K_B, 7
        SET16 K_P, $F000
        STI K_A, $5A
        KCALL k_fwrite
        POST k_fwrite
        PRE
        STI K_B, 7
        SET16 K_P, $F000
        KCALL k_ferase
        POST k_ferase
        PRE
        KCALL k_version
        POST k_version

        ; ---- OS calls
        PRE
        STI K_P, P_T
        STI K_A, 1              ; write
        KCALL f_open
        MOVM K_N, K_B           ; (the handle, kept across POST)
        POST f_open
        MOVM FH, K_N
        MOVM K_A, FH            ; (FH is in bank 0)
        PRE
        STI K_B, 'a'
        KCALL f_putc
        POST f_putc
        MOVM K_A, FH            ; (FH is in bank 0)
        PRE
        STI K_P, P_U            ; writes "/u"
        KCALL f_puts
        POST f_puts
        MOVM K_A, FH            ; (FH is in bank 0)
        PRE
        KCALL f_close
        POST f_close
        PRE
        STI K_P, P_T
        STI K_A, 0              ; read
        KCALL f_open
        MOVM K_N, K_B
        POST f_open
        MOVM FH, K_N
        MOVM K_A, FH            ; (FH is in bank 0)
        PRE
        KCALL f_getc
        POST f_getc
        MOVM K_A, FH            ; (FH is in bank 0)
        PRE
        STI K_B, 0
        SET16 K_N, 0
        KCALL f_seek
        POST f_seek
        MOVM K_A, FH            ; (FH is in bank 0)
        PRE
        STI K_P, BUF
        STI K_B, 8
        KCALL f_gets
        POST f_gets
        MOVM K_A, FH            ; (FH is in bank 0)
        PRE
        KCALL f_close
        POST f_close
        PRE
        STI K_P, P_T
        STI K_N, INFO
        KCALL f_stat
        POST f_stat
        PRE
        STI K_P, P_R
        STI K_A, 0
        STI K_N, INFO
        KCALL f_readdir
        POST f_readdir
        PRE
        STI K_P, P_D
        KCALL f_mkdir
        POST f_mkdir
        PRE
        STI K_P, P_D
        KCALL f_chdir
        POST f_chdir
        PRE
        STI K_P, BUF
        STI K_B, 16
        KCALL f_getcwd
        POST f_getcwd
        PRE
        STI K_P, P_R
        KCALL f_chdir
        POST f_chdir
        PRE
        STI K_P, P_T
        STI K_N, P_U
        KCALL f_rename
        POST f_rename
        PRE
        STI K_P, P_U
        KCALL f_delete
        POST f_delete
        PRE
        KCALL f_free
        POST f_free
        PRE
        STI K_P, BUF
        STI K_B, 16
        KCALL k_getargs
        POST k_getargs
        PRE
        STI K_P, BUF
        STI K_B, 8
        STI K_A, 1              ; a field
        KCALL k_edline
        POST k_edline
        PRE
        KCALL k_uptime
        POST k_uptime
        PRE
        STI K_P, P_U            ; (no such script: it ends at once)
        KCALL k_script
        POST k_script

        KNEWLINE
        KPRINTLN "done"
        CLR
        RET

; after a call that got any of them wrong, print its address and a letter
; for each: B (BANK not 5), S (SEL not 1), P (PAGE not 0), then a space
check:
        LD2 R_SP, R_BASE
        EQU
        PSH
        LD R_BK
        EQI 5
        POPY
        AND
        PSH
        LD R_SL
        EQI 1
        POPY
        AND
        PSH
        LD R_PG
        EQI $2E
        POPY
        AND
        IFZ
            LD R_ID+1
            KPUTHEX
            LD R_ID
            KPUTHEX
            LD R_BK
            EQI 5
            IFZ
                KPUTI 'B'
            ENDIF
            LD R_SL
            EQI 1
            IFZ
                KPUTI 'S'
            ENDIF
            LD R_PG
            EQI $2E
            IFZ
                KPUTI 'P'
            ENDIF
            LD2 R_SP, R_BASE
            EQU
            IFZ
                KPUTI 'D'
            ENDIF
            KPUTI ' '
        ENDIF
        RET

empty:  .asciz ""
