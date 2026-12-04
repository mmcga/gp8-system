; ============================================================================
; shell.asm - the GP8K command shell
;
; Runs in bank SH_BANK.  Uses only public system calls for its work (the
; same ones applications use), except `format`, the console (prompt
; placement, capture) and the viewer.
;
; Screen: the prompt is always on the bottom row; output appears above
; it and scrolls up.  Commands that list things (ls, help, pwd, df) run
; with the console capturing their output: if it fits in the 7 rows above
; the prompt it is printed there, else the viewer shows it (arrow keys,
; PgUp/PgDn, q).  cat, more/view and xd use the viewer for files.
; ============================================================================

        .pool shell
        .var sh_line, 48        ; command line
        .var sh_cmd, PATH_MAX+1 ; command word / path scratch
        .var sh_info, FI_LEN    ; f_stat / f_readdir result
        .var sh_p               ; parse pointer
        .var sh_argp            ; start of the arguments in sh_line
        .var sh_w1              ; first / second argument (0 = none)
        .var sh_w2
        .var sh_h1              ; open handles ($FF = none)
        .var sh_h2
        .var sh_i
        .var sh_ch
        .var sh_cap             ; 1: the running command's output is captured
        .var sh_flag            ; flags of the command (table)
        .var sh_prev            ; recv: the previous byte
        .var sh_tp, 2           ; table pointer
        .var sh_off, 2          ; xd offset
        .var sh_n
        .var sh_ln, 2           ; script lines still to read (sc_next)
        .var sh_zero
        .var sh_force           ; cp -f
        .pool main

.macro SHPUT base               ; RAM[base + RAM[sh_i]] <- X  (X kept)
        PSH
        LD sh_i
        ADDI \base
        SEL
        CPY
        SEL
        POP
        WRI
.endm

; ---- entry and main loop ---------------------------------------------------------

sh_start:
        LDX SH_BANK
        SBK
        STI sh_h1, $FF
        STI sh_h2, $FF
        STI sh_cap, 0           ; (RAM is random after power-on)
sh_main:
        LDX SH_BANK
        SBK
        CLR
        SPG
        EMP
        NORMSEL
        CALL sh_closeall
        LD sh_cap               ; a captured command ended: show its output
        IFNZ
            STI sh_cap, 0
            CALL sh_showcap
        ENDIF
        LDX CON_BANK            ; the prompt goes on the bottom row
        SBK
        CALL con_bottom
        LDX SH_BANK
        SBK
        STI K_P, sh_cmd         ; prompt: the current directory
        STI K_B, PATH_MAX+1
        CALL f_getcwd
        IFNZ
            STI sh_cmd, '?'
            STI sh_cmd+1, 0
        ENDIF
        STI sh_p, sh_cmd        ; long: "..<the last 18 characters>"
        DO
            LDP sh_p
            BREAKZ
            INCM sh_p
        FOREVER
        LD sh_p
        SUBI sh_cmd
        GTI 20
        IFNZ
            KPUTI '.'
            KPUTI '.'
            LD sh_p
            SUBI 18
            ST sh_p
        ELSE
            STI sh_p, sh_cmd
        ENDIF
        CALL sh_puts
        KPRINT "> "
        CALL sc_next
        IFZ
            STI K_P, sh_line
            STI K_B, 47
            CALL k_readln
        ENDIF
        STI sh_p, sh_line
        CALL sh_skipsp
        LDP sh_p
        BZ sh_main
        CALL sh_word            ; command word -> sh_cmd
        STI sh_w1, 0
        STI sh_w2, 0
        CALL sh_find
        BZ sh_exec
        LD sh_flag
        ANDI 1
        IFNZ                    ; capture this command's output
            STI sh_cap, 1
            LDX CON_BANK
            SBK
            CALL con_capon
            LDX SH_BANK
            SBK
        ENDIF
        LD sh_tp                ; jump to the handler
        PSH
        LD sh_tp+1
        POPY
        GTO

; copy the word at sh_p into sh_cmd; sh_argp <- what follows it
sh_word:
        STI sh_i, 0
        DO
            LDP sh_p
            BREAKZ
            EQI ' '
            BREAKNZ
            LD sh_i
            EQI PATH_MAX
            BNZ sh_toolong
            LDP sh_p
            SHPUT sh_cmd
            INCM sh_i
            INCM sh_p
        FOREVER
        CLR
        SHPUT sh_cmd
        CALL sh_skipsp
        MOVM sh_argp, sh_p
        RET

sh_toolong:
        KPRINTLN "too long"
        J sh_main

; while a script runs (k_script, or /autoexec at power-on): X <- 1 and
; sh_line <- its next line, shown after the prompt.  The file is reopened
; every time (programs close all files) and the lines already run are
; skipped.  A key typed while a script runs stops it and is dropped.
sc_next:
        LDX OSX_BANK            ; (the script state is the core's)
        SBK
        LD sc_on
        BZ .none
        INC16 sc_line           ; lines to read
        LD2 sc_line, sc_line+1
        BOR
        BZ .many                ; (65535 lines run)
        LD sc_line+1
        PSH
        LD sc_line
        PSH
        STI K_P, sc_path
        CLR                     ; (read)
        ST K_A
        CALL f_open
        PSH
        LDX SH_BANK
        SBK
        POP
        IFNZ
            POP
            POP
            J .stop
        ENDIF
        POP
        ST sh_ln
        POP
        ST sh_ln+1
        MOVM sh_h1, K_B
        DO
            MOVM K_A, sh_h1
            STI K_P, sh_line
            STI K_B, 47
            CALL f_gets
            LD K_B
            BNZ .stop           ; the end (or an error)
            DEC16 sh_ln
            LD2 sh_ln, sh_ln+1
            BOR
        WHILENZ
        LD K_N                  ; the line was cut (over 47 characters):
        IFNZ                    ; stop the script rather than run the
            KPRINTLN "script line too long"   ; part that was read
.quit:      CALL .stop
            STI sh_line, 0      ; an empty line: a new prompt
            LDX 1
            RET
        ENDIF
        IEM                     ; a key typed?
        BZ .key
        STI sh_p, sh_line
        CALL sh_puts
        KPRINTLN ""
        CALL sh_closeall
        LDX 1
        RET
.many:  KPRINTLN "script too long"      ; (more than 65535 lines)
        J .quit
.key:   CLI                     ; a key stopped the script: drop it
.stop:                          ; (at the end, keys typed ahead are kept)
        LDX OSX_BANK
        SBK
        STI sc_on, 0
.none:
        LDX SH_BANK
        SBK
        CALL sh_closeall
        CLR
        RET

; close handles a command left open (errors, q in the pager)
sh_closeall:
        LD sh_h1
        EQI $FF
        IFZ
            MOVM K_A, sh_h1
            CALL f_close
            STI sh_h1, $FF
        ENDIF
        LD sh_h2
        EQI $FF
        IFZ
            MOVM K_A, sh_h2
            CALL f_close
            STI sh_h2, $FF
        ENDIF
        RET

sh_skipsp:
        DO
            LDP sh_p
            EQI ' '
            BREAKZ
            INCM sh_p
        FOREVER
        RET

; split the arguments in place: sh_w1, sh_w2 (0 = missing)
sh_split:
        MOVM sh_p, sh_argp
        LDP sh_p
        IFZ
            RET
        ENDIF
        MOVM sh_w1, sh_p
        CALL .word
        CALL sh_skipsp
        LDP sh_p
        IFZ
            RET
        ENDIF
        MOVM sh_w2, sh_p
        CALL .word
        RET
.word:                          ; advance to the end of a word, terminate it
        DO
            LDP sh_p
            BREAKZ
            EQI ' '
            IFNZ
                CLR
                STP sh_p
                INCM sh_p
                RET
            ENDIF
            INCM sh_p
        FOREVER
        RET

; print the RAM string at sh_p
sh_puts:
        DO
            LDP sh_p
            BREAKZ
            KPUTC
            INCM sh_p
        FOREVER
        RET

; look sh_cmd up in the command table: X = 1 and sh_tp = handler
sh_find:
        SET16 sh_tp, sh_cmds
.entry:
        LPMP sh_tp
        IFZ
            RET                 ; end of the table
        ENDIF
        STI sh_i, 0
.cmp:
        LPMP sh_tp
        ST sh_ch
        LD sh_i
        ADDI sh_cmd
        RDX
        PSH
        LD sh_ch
        POPY
        EQU
        BZ .skip
        LD sh_ch
        BZ .match
        INC16 sh_tp
        INCM sh_i
        J .cmp
.skip:                          ; to the end of this name, past the address
        LPMP sh_tp
        ST sh_ch
        INC16 sh_tp
        LD sh_ch
        BNZ .skip
        INC16 sh_tp             ; address (2), flags (1)
        INC16 sh_tp
        INC16 sh_tp
        J .entry
.match:
        INC16 sh_tp
        LPMP sh_tp
        PSH
        INC16 sh_tp
        LPMP sh_tp
        PSH
        INC16 sh_tp
        LPMP sh_tp
        ST sh_flag
        POP
        ST sh_tp+1
        POP
        ST sh_tp
        LDX 1
        RET

; show the captured output: in place if it fits, else in the viewer
sh_showcap:
        LDX CON_BANK
        SBK
        CALL con_capoff
        MOVM K_N, con_cpos
        MOVM K_N+1, con_cpos+1
        MOVM K_B, con_covf      ; (kept for the note below)
        LDX SH_BANK
        SBK
        MOVM sh_n, K_B
        STI K_A, $FF
        STI K_B, 2              ; text, inline when it fits
        STI K_P, 0
        STI K_T0, sh_cmd        ; title: the command
        CALL vw_start
        LD sh_n
        IFNZ
            KPRINTLN "(output cut: too long)"
        ENDIF
        RET

; X <- 1 if sh_w1 is missing (message printed)
sh_need1:
        CALL sh_split
        LD sh_w1
        IFZ
sh_noarg:
            KPRINTLN "argument?"
            J sh_main
        ENDIF
        RET

sh_need2:
        CALL sh_need1
        LD sh_w2
        IFZ
            KPRINTLN "2 arguments?"
            J sh_main
        ENDIF
        RET

; print the message for error K_A (if any) and return to the prompt
sh_check:
        LD K_A
        IFNZ
            CALL sh_perr
        ENDIF
        J sh_main

; print the message for error K_A
sh_perr:
        LD K_A
        GTI E_IO
        IFNZ
            STI K_A, 0          ; (unknown codes: no message)
        ENDIF
        LD K_A
        DBL
        ADDI lo(sh_errtab)      ; table of 17 pointers, no page crossing
        ST sh_tp
        LDX hi(sh_errtab)
        ST sh_tp+1
        LPMP sh_tp
        ST K_P
        INC16 sh_tp
        LPMP sh_tp
        ST K_P+1
        CALL k_puts
        KNEWLINE
        RET

; ---- commands ---------------------------------------------------------------------------

c_help:                         ; (captured: shown by the viewer)
        SET16 K_P, sh_help
        DO
            CALL k_puts         ; (k_puts leaves K_P as it is)
            KNEWLINE
            DO                  ; next line: skip past the NUL
                LPMP K_P
                PSH
                INC16 K_P
                POP
            WHILENZ
            LPMP K_P
        WHILENZ
        J sh_main

c_cls:
        KPUTI FF
        J sh_main

c_pwd:
        STI K_P, sh_line
        STI K_B, 48
        CALL f_getcwd
        BNZ sh_check
        STI sh_p, sh_line
        CALL sh_puts
        KNEWLINE
        J sh_main

c_cd:
        CALL sh_split
        LD sh_w1
        IFZ                     ; "cd" alone: the root
            STI sh_cmd, '/'
            STI sh_cmd+1, 0
            STI sh_w1, sh_cmd
        ENDIF
        MOVM K_P, sh_w1
        CALL f_chdir
        J sh_check

c_mkdir:
        CALL sh_need1
        MOVM K_P, sh_w1
        CALL f_mkdir
        J sh_check

c_rm:                           ; files only
        CALL sh_need1
        CALL sh_stat1
        LD sh_info+FI_TYPE
        EQI T_DIR
        IFNZ
            STI K_A, E_ISDIR
            J sh_check
        ENDIF
        MOVM K_P, sh_w1
        CALL f_delete
        J sh_check

c_rmdir:                        ; empty directories only
        CALL sh_need1
        CALL sh_stat1
        LD sh_info+FI_TYPE
        EQI T_DIR
        IFZ
            STI K_A, E_NOTDIR
            J sh_check
        ENDIF
        MOVM K_P, sh_w1
        CALL f_delete
        J sh_check

; f_stat sh_w1 -> sh_info; errors end the command
sh_stat1:
        MOVM K_P, sh_w1
        STI K_N, sh_info
        CALL f_stat
        BNZ sh_check
        RET

c_mv:
        CALL sh_need2
        MOVM K_P, sh_w1
        MOVM K_N, sh_w2
        CALL f_rename
        J sh_check

c_touch:
        CALL sh_need1
        MOVM K_P, sh_w1
        STI K_N, sh_info
        CALL f_stat
        IFZ
            JP sh_main          ; exists: nothing to do
        ENDIF
        CALL sh_open1w
        J sh_main

; open sh_w1 for reading -> sh_h1
sh_open1r:
        MOVM K_P, sh_w1
        STI K_A, 0
        CALL f_open
        BNZ sh_check
        MOVM sh_h1, K_B
        RET

; open sh_w1 for writing -> sh_h1
sh_open1w:
        MOVM K_P, sh_w1
        STI K_A, 1
        CALL f_open
        BNZ sh_check
        MOVM sh_h1, K_B
        RET

; X = byte from sh_h1, K_B = status
sh_get1:
        MOVM K_A, sh_h1
        CALL f_getc
        RET

c_cat:                          ; print a short file, view a long one
        STI sh_flag, 2
        J sh_view
c_more:                         ; more / view: always the viewer
        STI sh_flag, 0
        J sh_view
c_xd:                           ; hex dump
        STI sh_flag, 3
        J sh_view
c_dis:                          ; instruction disassembly (always paged)
        STI sh_flag, 4
sh_view:
        CALL sh_need1
        CALL sh_stat1
        LD sh_info+FI_TYPE
        EQI T_DIR
        IFNZ
            STI K_A, E_ISDIR
            J sh_check
        ENDIF
        LD sh_flag
        EQI 4
        IFNZ
            LD sh_info+FI_SIZE+2
            IFNZ
                KPRINTLN "dis: max 65535 bytes"
                J sh_main
            ENDIF
        ENDIF
        CALL sh_open1r
        MOVM K_A, sh_h1
        MOVM K_B, sh_flag
        MOVM K_N, sh_info+FI_SIZE
        MOVM K_N+1, sh_info+FI_SIZE+1
        MOVM K_P, sh_info+FI_SIZE+2
        STI K_T0, sh_info       ; title: the file's name
        CALL vw_start
        J sh_main

; write f: lines from the keyboard until a line "."
c_write:
        CALL sh_need1
        CALL sh_open1w
        MOVM sh_p, sh_w1        ; the lines are read into sh_line, where
        STI sh_i, 0             ; the name is: keep it in sh_cmd, for
        DO                      ; sh_fail1 (f_open took it: it fits)
            LDP sh_p
            SHPUT sh_cmd
            BREAKZ
            INCM sh_i
            INCM sh_p
        FOREVER
        STI sh_w1, sh_cmd
        DO
            STI K_P, sh_line
            STI K_B, 47
            CALL k_readln
            LD sh_line
            EQI '.'
            PSH
            LD sh_line+1
            ISZ
            POPY
            AND
            BREAKNZ
            MOVM K_A, sh_h1
            STI K_P, sh_line
            CALL f_puts
            BNZ sh_fail1
            MOVM K_A, sh_h1
            STI K_B, LF
            CALL f_putc
            BNZ sh_fail1
        FOREVER
        J sh_main

; a write into a new file failed (error K_A): close it and delete it, so
; that no partial file is left behind
sh_fail1:                       ; the file sh_w1
        MOVM K_P, sh_w1
        J sh_wfail
sh_fail2:                       ; the file sh_w2
        MOVM K_P, sh_w2
sh_wfail:                       ; the file K_P
        MOVM sh_n, K_A
        CALL sh_closeall
        CALL f_delete
        MOVM K_A, sh_n
        J sh_check

; recv f: raw text until ESC (CR and CR LF become LF)
c_recv:
        CALL sh_need1
        CALL sh_open1w
        KPRINTLN "send; ESC ends"
        STI sh_off, 0
        STI sh_off+1, 0
        STI sh_prev, 0
        STI sh_n, 0             ; an error: the rest is read, not written
        DO
            CALL k_getc
            ST sh_ch
            EQI ESC
            BREAKNZ
            LD sh_ch
            EQI LF
            IFNZ                ; LF right after CR: already written
                LD sh_prev
                EQI CR
                IFNZ
                    STI sh_prev, LF
                    J .next
                ENDIF
            ENDIF
            MOVM sh_prev, sh_ch
            EQI CR
            IFNZ
                STI sh_ch, LF
            ENDIF
            LD sh_n
            BNZ .next
            MOVM K_A, sh_h1
            MOVM K_B, sh_ch
            CALL f_putc
            ST sh_n
            BNZ .next
            INC16 sh_off
.next:
        FOREVER
        MOVM K_N, sh_off
        MOVM K_N+1, sh_off+1
        CALL k_putdec16
        KPRINTLN " bytes"
        MOVM K_A, sh_n
        BNZ sh_fail1
        J sh_main

; cp [-f] a b  (b may be a directory; -f: replace an existing file)
c_cp:
        STI sh_force, 0
        MOVM sh_p, sh_argp
        LDP sh_p
        EQI '-'
        IFNZ
            INCM sh_p
            LDP sh_p
            EQI 'f'
            IFNZ
                INCM sh_p
                LDP sh_p
                EQI ' '
                IFNZ
                    STI sh_force, 1
                    CALL sh_skipsp
                    MOVM sh_argp, sh_p
                ENDIF
            ENDIF
        ENDIF
        CALL sh_need2
        CALL sh_open1r
        MOVM K_P, sh_w2         ; into a directory: b/<name of a>
        STI K_N, sh_info
        CALL f_stat
        IFZ
            LD sh_info+FI_TYPE
            EQI T_DIR
            IFNZ
                CALL sh_join
                MOVM K_P, sh_w2
                STI K_N, sh_info
                CALL f_stat
            ENDIF
        ENDIF
        IFZ                     ; (X = 0: the destination exists)
            LD sh_force
            IFZ
                STI K_A, E_EXIST
                J sh_check
            ENDIF
        ENDIF
        MOVM K_P, sh_w2
        STI K_A, 1
        CALL f_open
        BNZ sh_check
        MOVM sh_h2, K_B
        DO                      ; 16-byte blocks (one handle switch each)
            STI sh_n, 0
            DO
                CALL sh_get1
                ST sh_ch
                LD K_B
                ST sh_prev      ; (the read status)
                BREAKNZ
                LD sh_ch
                PSH
                LD sh_n
                ADDI sh_info
                SEL
                CPY
                SEL
                POP
                WRI
                INCM sh_n
                EQI 16
            WHILEZ
            STI sh_i, 0
            DO
                LD2 sh_i, sh_n
                EQU
                BREAKNZ
                MOVM K_A, sh_h2
                LD sh_i
                ADDI sh_info
                RDX
                ST K_B
                CALL f_putc
                BNZ sh_fail2
                INCM sh_i
            FOREVER
            LD sh_n
            EQI 16
        WHILENZ
        LD sh_prev              ; a corrupted source: say so (the copy
        EQI E_IO                ; keeps what could be read)
        BZ sh_main
        STI K_A, E_IO
        J sh_check

; sh_cmd <- sh_w2 + "/" + last component of sh_w1; sh_w2 <- sh_cmd
sh_join:
        STI sh_i, 0
        MOVM sh_p, sh_w2
        DO
            LDP sh_p
            BREAKZ
            ST sh_ch
            CALL .put
            INCM sh_p
        FOREVER
        STI sh_ch, '/'
        CALL .put
        MOVM sh_p, sh_w1        ; find the last '/' of sh_w1
        MOVM sh_n, sh_w1
        DO
            LDP sh_p
            BREAKZ
            EQI '/'
            IFNZ
                LD sh_p
                INC
                ST sh_n
            ENDIF
            INCM sh_p
        FOREVER
        MOVM sh_p, sh_n
        DO
            LDP sh_p
            ST sh_ch
            CALL .put
            LD sh_ch
            BREAKZ
            INCM sh_p
        FOREVER
        STI sh_w2, sh_cmd
        RET
.put:                           ; sh_cmd[sh_i++] <- sh_ch
        LD sh_i
        EQI PATH_MAX+1
        BNZ sh_toolong
        LD sh_ch
        SHPUT sh_cmd
        INCM sh_i
        RET

c_df:
        CALL f_free
        BNZ sh_check
        MOVM sh_n, K_B
        MOVM sh_i, K_N          ; KB = sectors * 3.5 (3580 bytes each)
        STI K_N, 0
        STI K_N+1, 0
        DO                      ; K_N = 7 * sectors
            LD sh_i
            BREAKZ
            LD K_N
            ADDI 7
            ST K_N
            LTI 7
            PSH
            LD K_N+1
            POPY
            ADD
            ST K_N+1
            DECM sh_i
        FOREVER
        LD K_N+1                ; / 2
        BTS
        ROR
        PSH
        LD K_N
        SHR
        POPY
        BOR
        ST K_N
        LD K_N+1
        SHR
        ST K_N+1
        CALL k_putdec16
        KPRINT "K free, "
        MOVM K_A, sh_n
        CALL k_putdec
        KPRINTLN " entries left"
        J sh_main

; ls [dir]
c_ls:
        CALL sh_split
        LD sh_w1
        IFZ
            STI sh_zero, 0
            STI sh_w1, sh_zero  ; "": the current directory
        ENDIF
        STI sh_n, 0             ; cursor
        DO
            MOVM K_P, sh_w1
            MOVM K_A, sh_n
            STI K_N, sh_info
            CALL f_readdir
            EQI E_EOF
            BREAKNZ
            LD K_A
            BNZ sh_check
            MOVM sh_n, K_B
            STI sh_p, sh_info
            CALL sh_puts
            LD sh_info+FI_TYPE
            EQI T_DIR
            IFNZ
                KPUTI '/'
            ELSE
                LD sh_p         ; pad to column 14
                SUBI sh_info
                ST sh_i
                DO
                    KPUTI ' '
                    INCM sh_i
                    EQI 14
                WHILEZ
                CALL sh_psize
            ENDIF
            KNEWLINE
        FOREVER
        J sh_main

; print the 24-bit size in sh_info: bytes below 64K, else KB
sh_psize:
        LD sh_info+FI_SIZE+2
        IFZ
            MOVM K_N, sh_info+FI_SIZE
            MOVM K_N+1, sh_info+FI_SIZE+1
            CALL k_putdec16
            RET
        ENDIF
        LD sh_info+FI_SIZE+1    ; size >> 10
        SHR
        SHR
        PSH
        LD sh_info+FI_SIZE+2
        ROR
        ROR
        ANDI $C0
        POPY
        BOR
        ST K_N
        LD sh_info+FI_SIZE+2
        SHR
        SHR
        ST K_N+1
        CALL k_putdec16
        KPUTI 'K'
        RET

c_format:
        KPRINT "erase ALL files? y/n "
        CALL k_getc
        ORI $20
        EQI 'y'
        IFZ
            KPRINTLN "no"
            J sh_main
        ENDIF
        KPRINTLN "formatting..."
        LDX FS_BANK
        SBK
        CALL fs_format          ; every sector, then an empty table + /bin
        LDX SH_BANK
        SBK
        KPRINTLN "done"
        J sh_main

c_mon:
        JP mon_enter            ; the kernel's monitor (o returns)

; run path [args]
c_run:
        MOVM sh_p, sh_argp
        LDP sh_p
        BZ sh_noarg
        CALL sh_word            ; the next word becomes the command
        ; fall into sh_exec

; Run as given, then search /bin for names without a slash.
sh_exec:
        STI K_P, sh_cmd
        MOVM K_N, sh_argp
        CALL k_exec             ; returns only on failure
        LD K_A                  ; not here (or a directory): try /bin
        EQI E_NOENT
        PSH
        LD K_A
        EQI E_ISDIR
        POPY
        BOR
        BZ sh_check
        STI sh_p, sh_cmd        ; a path: do not search
        DO
            LDP sh_p
            BREAKZ
            EQI '/'
            BNZ sh_check
            INCM sh_p
        FOREVER
        LD sh_p                 ; length + 5 must fit
        SUBI sh_cmd
        GTI PATH_MAX-5
        BNZ .unknown
        DO                      ; shift right by 5, including the NUL
            LDP sh_p
            PSH
            LD sh_p
            ADDI 5
            SEL
            CPY
            SEL
            POP
            WRI
            LD sh_p
            EQI sh_cmd
            BREAKNZ
            DECM sh_p
        FOREVER
        STI sh_cmd, '/'
        STI sh_cmd+1, 'b'
        STI sh_cmd+2, 'i'
        STI sh_cmd+3, 'n'
        STI sh_cmd+4, '/'
        STI K_P, sh_cmd
        MOVM K_N, sh_argp
        CALL k_exec
        LD K_A
        EQI E_NOENT
        BZ sh_check
.unknown:
        KPRINTLN "unknown command"
        J sh_main

; ---- tables -----------------------------------------------------------------------------

; Resident tools run with the application ABI without rewriting flash.
c_edit:
        SET16 K_T0, ed_main
        J sh_tool
c_hexedit:
        SET16 K_T0, hx_main
        J sh_tool
c_asm:
        SET16 K_T0, as_main
sh_tool:
        LD K_T0
        PSH
        LD K_T1
        PSH
        MOVM K_N, sh_argp
        STI K_SAVBANK, SH_BANK
        LDX FS_BANK
        SBK
        CALL x_setargs
        CALL fs_closeall
        POP
        ST K_T1
        POP
        ST K_T0
        JP os_launch

; name, handler, flags (bit 0: capture the output)
sh_cmds:
        .asciz "os"
        .dw c_os
        .db 0
        .asciz "dis"
        .dw c_dis
        .db 0
        .asciz "hexedit"
        .dw c_hexedit
        .db 0
        .asciz "edit"
        .dw c_edit
        .db 0
        .asciz "asm"
        .dw c_asm
        .db 0
        .asciz "ls"
        .dw c_ls
        .db 1
        .asciz "cd"
        .dw c_cd
        .db 0
        .asciz "pwd"
        .dw c_pwd
        .db 1
        .asciz "mkdir"
        .dw c_mkdir
        .db 0
        .asciz "rmdir"
        .dw c_rmdir
        .db 0
        .asciz "rm"
        .dw c_rm
        .db 0
        .asciz "mv"
        .dw c_mv
        .db 0
        .asciz "cp"
        .dw c_cp
        .db 0
        .asciz "cat"
        .dw c_cat
        .db 0
        .asciz "more"
        .dw c_more
        .db 0
        .asciz "view"
        .dw c_more
        .db 0
        .asciz "xd"
        .dw c_xd
        .db 0
        .asciz "write"
        .dw c_write
        .db 0
        .asciz "recv"
        .dw c_recv
        .db 0
        .asciz "touch"
        .dw c_touch
        .db 0
        .asciz "df"
        .dw c_df
        .db 1
        .asciz "run"
        .dw c_run
        .db 0
        .asciz "format"
        .dw c_format
        .db 0
        .asciz "mon"
        .dw c_mon
        .db 0
        .asciz "cls"
        .dw c_cls
        .db 0
        .asciz "help"
        .dw c_help
        .db 1
        .asciz "?"
        .dw c_help
        .db 1
        .db 0

sh_help:
        .asciz "files (paths: /a/b, a/b, .., .)"
        .asciz " ls [dir]     list a directory"
        .asciz " cd [dir]     change directory"
        .asciz " pwd          where am I"
        .asciz " mkdir d      make directory"
        .asciz " rmdir d      remove if empty"
        .asciz " rm f         remove a file"
        .asciz " mv a b       rename / move"
        .asciz " cp [-f] a b  copy (b: file/dir)"
        .asciz " touch f      new empty file"
        .asciz " df           free space"
        .asciz "show"
        .asciz " cat f        print (long: view)"
        .asciz " more f, view f  scroll a file"
        .asciz " xd f         hex dump"
        .asciz " dis f        disassemble"
        .asciz " os [part]    inspect the OS"
        .asciz "  (arrows PgUp PgDn, q = back)"
        .asciz "make"
        .asciz " write f      type lines, '.' ends"
        .asciz " recv f       paste, ESC ends"
        .asciz " edit f       text editor"
        .asciz " hexedit f    hex editor"
        .asciz " asm src [out]  assembler"
        .asciz "run"
        .asciz " prog [args]  from . or /bin"
        .asciz " run p [args] any path"
        .asciz "system"
        .asciz " format       erase all"
        .asciz " mon          monitor (o: back)"
        .asciz " cls          clear screen"
        .asciz "line: arrows, Home/End, Del,"
        .asciz " Up = last line, Esc = clear"
        .db 0

sh_e0:  .asciz "ok"
sh_e1:  .asciz "end of file"
sh_e2:  .asciz "not found"
sh_e3:  .asciz "exists"
sh_e4:  .asciz "not a directory"
sh_e5:  .asciz "is a directory"
sh_e6:  .asciz "not empty"
sh_e7:  .asciz "no space"
sh_e8:  .asciz "bad name"
sh_e9:  .asciz "bad handle"
sh_e10: .asciz "busy"
sh_e11: .asciz "invalid"
sh_e12: .asciz "too many open"
sh_e13: .asciz "no file system"
sh_e14: .asciz "not executable"
sh_e15: .asciz "out of range"
sh_e16: .asciz "corrupted file"
        .if lo($) > 256-34       ; (sh_perr adds 2 * code to the low byte)
        .align 64
        .endif
sh_errtab:
        .dw sh_e0, sh_e1, sh_e2, sh_e3, sh_e4, sh_e5, sh_e6, sh_e7
        .dw sh_e8, sh_e9, sh_e10, sh_e11, sh_e12, sh_e13, sh_e14, sh_e15
        .dw sh_e16
