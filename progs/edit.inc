; ============================================================================
; edit.inc - the text editor (/bin/edit) and the editing primitives the
; binary editor shares
;
;   edit file
;
;   rows 0-6  the text, long lines wrapped at 32 columns
;   row 7     status: name, * when modified, line/lines, column - or a
;             message (until the next key), or a prompt
;
; Typing inserts at the cursor.  Enter splits the line, Backspace / Del
; delete before / at the cursor, Tab inserts spaces to the next multiple
; of 8, arrows / Home / End / PgUp / PgDn move.  ESC opens the command
; row: s save, w save as, x save and quit, q quit (a second q discards
; changes), f find, n find next, g go to line, h help; ESC or any other
; key returns to the text.
;
; Runs as an application (BANK 0) and uses only system calls.  The text is
; a gap buffer in RAM banks 2-55 (6912 bytes): the text before the cursor
; at the start, the text after it at the end.  The editor draws with raw
; OUT; the shell's screen is restored when it exits.
; ============================================================================

ED_BANK  = 2                    ; banks 2..55
ED_CAP   = 54*128               ; 6912 bytes
ED_ROWS  = 7
ED_IN    = 32                   ; longest find text / line number / name

        .cvar ed_gs, 2          ; gap start = cursor (logical position)
        .cvar ed_ge, 2          ; gap end (physical)
        .cvar ed_n, 2           ; text length
        .cvar ed_top, 2         ; first shown row (logical start)
        .cvar ed_cr, 2          ; start of the cursor's row
        .cvar ed_i, 2           ; positions / scratch
        .cvar ed_j, 2
        .cvar ed_t, 2
        .cvar ed_p, 2           ; physical address for ed_pget / ed_pput
        .cvar ed_line, 2        ; cursor line (1-based)
        .cvar ed_lines, 2       ; number of lines
        .cvar ed_msg, 2         ; message for the status row (0 = none)
        .cvar ed_want           ; column kept by Up / Down
        .cvar ed_mod            ; 1 = modified
        .cvar ed_qarm           ; 1 = q pressed once with unsaved changes
        .cvar ed_h              ; file handle
        .cvar ed_ch
        .cvar ed_v
        .cvar ed_f              ; flag scratch
        .cvar ed_k
        .cvar ed_row            ; drawing
        .cvar ed_col
        .cvar ed_crow           ; where the cursor is on the screen
        .cvar ed_ccol
        .cvar ed_pa
        .cvar ed_pb
        .cvar ed_s, 2           ; ed_nextrow scratch
        .cvar ed_dir            ; ed_updown: 0 up, 1 down
        .cvar ed_ex             ; drawing: the row exists
        .cvar ed_pr             ; ed_dec16: a digit was printed
        .cvar ed_vk             ; ed_show: rows counted
        .cvar ed_binary         ; 1: preserve all bytes and use hex editor UI
        .cvar hx_mode           ; 0 hex, 1 ASCII
        .cvar hx_half           ; pending high nibble in hex mode
        .cvar hx_nibble
        .cvar ed_out            ; save destination: ed_name or binary staging path
        .pool edit
        .var ed_name, PATH_MAX+1
        .var ed_in, ED_IN+1     ; prompt input
        .var ed_pat, ED_IN+1    ; the find text
        .var ed_info, FI_LEN
        .pool main

; ---- 16-bit helpers (common RAM) ---------------------------------------------

.macro MOV16 d, s
        MOVM \d, \s
        MOVM (\d)+1, (\s)+1
.endm

.macro LT16 a, b                ; X <- a < b (unsigned)
        LD2 (\a)+1, (\b)+1
        EQU
        IFNZ
            LD2 \a, \b
            LTU
            ST ed_f
        ELSE
            LD2 (\a)+1, (\b)+1
            LTU
            ST ed_f
        ENDIF
        LD ed_f
.endm

.macro EQ16 a, b                ; X <- a == b
        LD2 \a, \b
        EQU
        PSH
        LD2 (\a)+1, (\b)+1
        EQU
        POPY
        AND
.endm

.macro EDMSG str                ; set the status message
        STI ed_msg, lo(%%m)
        STI ed_msg+1, hi(%%m)
        J %%e
%%m:    .asciz \str
%%e:
.endm

.macro ROUT v                   ; raw output of a constant
        LDX \v
        OUT
.endm

; ---- buffer access -------------------------------------------------------------

; ed_pa, ed_pb <- address and bank of physical position ed_p
ed_paddr:
        LD ed_p
        ORI $80
        ST ed_pa
        LD ed_p
        ROL
        BTS
        PSH
        LD ed_p+1
        DBL
        POPY
        BOR
        ADDI ED_BANK
        ST ed_pb
        RET

; X <- byte at physical ed_p
ed_pget:
        CALL ed_paddr
        LD ed_pa
        PSH
        LD ed_pb
        SBK
        POP
        RDX
        PSH
        CLR
        SBK
        POP
        RET

; byte at physical ed_p <- ed_v
ed_pput:
        CALL ed_paddr
        LD ed_v
        PSH
        LD ed_pa
        PSH
        LD ed_pb
        SBK
        POPY
        POP
        WRI
        CLR
        SBK
        RET

; X <- byte at logical position ed_i (< ed_n)
ed_get:
        LT16 ed_i, ed_gs
        IFNZ
            MOV16 ed_p, ed_i
        ELSE                    ; after the gap: + (ge - gs)
            LD2 ed_ge, ed_gs
            SUB
            ST ed_p
            LD2 ed_ge, ed_gs
            LTU
            PSH
            LD2 ed_ge+1, ed_gs+1
            SUB
            POPY
            SUB
            ST ed_p+1
            LD2 ed_p, ed_i
            ADD
            ST ed_p
            LD2 ed_p, ed_i
            LTU
            PSH
            LD2 ed_p+1, ed_i+1
            ADD
            POPY
            ADD
            ST ed_p+1
        ENDIF
        CALL ed_pget
        RET

; ed_n <- gs + (CAP - ge)
ed_len:
        SET16 ed_n, ED_CAP
        LD2 ed_n, ed_ge         ; n -= ge
        LTU
        PSH
        LD2 ed_n, ed_ge
        SUB
        ST ed_n
        LD2 ed_n+1, ed_ge+1
        SUB
        POPY
        SUB
        ST ed_n+1
        LD2 ed_n, ed_gs         ; n += gs
        ADD
        ST ed_n
        LD2 ed_n, ed_gs
        LTU
        PSH
        LD2 ed_n+1, ed_gs+1
        ADD
        POPY
        ADD
        ST ed_n+1
        RET

; ---- editing primitives ---------------------------------------------------------

; cursor one left: X <- 1 if it moved
ed_left:
        LD2 ed_gs, ed_gs+1
        BOR
        IFZ
            RET
        ENDIF
        DEC16 ed_gs
        DEC16 ed_ge
        MOV16 ed_p, ed_gs
        CALL ed_pget
        ST ed_v
        MOV16 ed_p, ed_ge
        CALL ed_pput
        LD ed_v
        EQI LF
        IFNZ
            DEC16 ed_line
        ENDIF
        LDX 1
        RET

; cursor one right: X <- 1 if it moved
ed_right:
        LD ed_ge+1
        EQI hi(ED_CAP)
        IFNZ
            LD ed_ge
            EQI lo(ED_CAP)
            IFNZ
                CLR
                RET
            ENDIF
        ENDIF
        MOV16 ed_p, ed_ge
        CALL ed_pget
        ST ed_v
        MOV16 ed_p, ed_gs
        CALL ed_pput
        INC16 ed_gs
        INC16 ed_ge
        LD ed_v
        EQI LF
        IFNZ
            INC16 ed_line
        ENDIF
        LDX 1
        RET

; move the cursor to logical ed_t
ed_moveto:
        DO
            LT16 ed_t, ed_gs
            BREAKZ
            CALL ed_left
        FOREVER
        DO
            LT16 ed_gs, ed_t
            BREAKZ
            CALL ed_right
            BREAKZ
        FOREVER
        RET

; insert ed_ch at the cursor
ed_insert:
        EQ16 ed_gs, ed_ge
        IFNZ
            EDMSG "text full (6912 bytes)"
            RET
        ENDIF
        MOVM ed_v, ed_ch
        MOV16 ed_p, ed_gs
        CALL ed_pput
        INC16 ed_gs
        STI ed_mod, 1
        LD ed_ch
        EQI LF
        IFNZ
            INC16 ed_line
            INC16 ed_lines
        ENDIF
        RET

; delete the character before the cursor
ed_backspace:
        LD2 ed_gs, ed_gs+1
        BOR
        IFZ
            RET
        ENDIF
        DEC16 ed_gs
        MOV16 ed_p, ed_gs
        CALL ed_pget
        EQI LF
        IFNZ
            DEC16 ed_line
            DEC16 ed_lines
        ENDIF
        STI ed_mod, 1
        RET

; delete the character at the cursor
ed_delete:
        LD ed_ge+1
        EQI hi(ED_CAP)
        IFNZ
            LD ed_ge
            EQI lo(ED_CAP)
            IFNZ
                RET
            ENDIF
        ENDIF
        MOV16 ed_p, ed_ge
        CALL ed_pget
        EQI LF
        IFNZ
            DEC16 ed_lines
        ENDIF
        INC16 ed_ge
        STI ed_mod, 1
        RET

; ---- rows ---------------------------------------------------------------------------

; ed_i <- start of the line holding position ed_i
ed_lstart:
        DO
            LD2 ed_i, ed_i+1
            BOR
            BREAKZ
            DEC16 ed_i
            CALL ed_get
            EQI LF
            IFNZ
                INC16 ed_i
                RET
            ENDIF
        FOREVER
        RET

; ed_i <- start of the display row holding position ed_i
ed_rowstart:
        MOV16 ed_j, ed_i
        CALL ed_lstart          ; ls
        LD2 ed_j, ed_i          ; d = pos - ls, rs = ls + (d & ~31)
        SUB
        ANDI $E0
        ST ed_t
        LD2 ed_j, ed_i
        LTU
        PSH
        LD2 ed_j+1, ed_i+1
        SUB
        POPY
        SUB
        ST ed_t+1
        LD2 ed_i, ed_t
        ADD
        ST ed_i
        LD2 ed_i, ed_t
        LTU
        PSH
        LD2 ed_i+1, ed_t+1
        ADD
        POPY
        ADD
        ST ed_i+1
        RET

; row start ed_i -> the next row's start.  X <- 0 if there is none.
; ed_j <- the last cursor position in the row.
ed_nextrow:
        STI ed_k, 0
        MOV16 ed_j, ed_i
        DO
            EQ16 ed_j, ed_n
            IFNZ
                CLR             ; the text ends in this row
                RET
            ENDIF
            LD ed_k
            EQI SCR_COLS
            IFNZ                ; a full row: the next starts here
                MOV16 ed_i, ed_j
                DEC16 ed_j
                LDX 1
                RET
            ENDIF
            MOV16 ed_s, ed_i
            MOV16 ed_i, ed_j
            CALL ed_get
            ST ed_v
            MOV16 ed_i, ed_s
            LD ed_v
            EQI LF
            IFNZ                ; the line ends: the next row after the LF
                MOV16 ed_i, ed_j
                INC16 ed_i
                LDX 1
                RET
            ENDIF
            INC16 ed_j
            INCM ed_k
        FOREVER

; row start ed_i -> the previous row's start.  X <- 0 if there is none.
ed_prevrow:
        LD2 ed_i, ed_i+1
        BOR
        IFZ
            RET
        ENDIF
        DEC16 ed_i              ; the character before the row
        CALL ed_get
        EQI LF
        IFNZ                    ; the previous line's last row
            CALL ed_rowstart
            LDX 1
            RET
        ENDIF
        INC16 ed_i              ; the same line: 32 back
        LD ed_i
        SUBI SCR_COLS
        ST ed_i
        LTI $100-SCR_COLS       ; borrow when the result wrapped
        NOTB
        PSH
        LD ed_i+1
        POPY
        SUB
        ST ed_i+1
        LDX 1
        RET

; the cursor up (ed_dir = 0) or down (ed_dir = 1) one row, keeping ed_want
ed_updown:
        MOV16 ed_i, ed_gs
        CALL ed_rowstart
        LD ed_dir
        IFZ
            CALL ed_prevrow
            ST ed_k
        ELSE
            CALL ed_nextrow
            ST ed_k
        ENDIF
        LD ed_k
        IFZ
            RET                 ; no such row
        ENDIF
        MOV16 ed_t, ed_i        ; target = min(row + want, last position)
        CALL ed_nextrow         ; (ed_j = last position of the row)
        LD ed_t
        PSH
        LD ed_want
        POPY
        ADD
        ST ed_i
        LD2 ed_i, ed_t          ; carry: the sum wrapped below the start
        LTU
        PSH
        LD ed_t+1
        POPY
        ADD
        ST ed_i+1
        LT16 ed_j, ed_i
        IFNZ
            MOV16 ed_i, ed_j
        ENDIF
        MOV16 ed_t, ed_i
        CALL ed_moveto
        RET

; ---- the screen ---------------------------------------------------------------------

; make the cursor's row visible, draw the text, the status row and the
; cursor
ed_show:
        ROUT ESC                ; hide the cursor while OUT redraws the screen
        ROUT 'C'
        ROUT 0
        CALL ed_len
        MOV16 ed_i, ed_gs
        CALL ed_rowstart
        MOV16 ed_cr, ed_i
        LT16 ed_cr, ed_top
        IFNZ
            MOV16 ed_top, ed_cr
        ELSE                    ; within 7 rows of the top?
            MOV16 ed_i, ed_top
            STI ed_vk, 0
            DO
                EQ16 ed_i, ed_cr
                BREAKNZ
                LD ed_vk
                EQI ED_ROWS-1
                IFNZ            ; too far: the cursor's row goes last
                    MOV16 ed_top, ed_cr
                    STI ed_vk, ED_ROWS-1
                    DO
                        MOV16 ed_i, ed_top
                        CALL ed_prevrow
                        BREAKZ
                        MOV16 ed_top, ed_i
                        DECM ed_vk
                    WHILENZ
                    BREAK
                ENDIF
                CALL ed_nextrow
                IFZ
                    BREAK
                ENDIF
                INCM ed_vk
            FOREVER
        ENDIF
        STI ed_crow, 0
        STI ed_ccol, 0
        MOV16 ed_i, ed_top      ; draw
        STI ed_ex, 1            ; (the row exists)
        STI ed_row, 0
        DO
            ROUT ESC
            ROUT 'Y'
            LD ed_row
            OUT
            ROUT 0
            STI ed_col, 0
            LD ed_ex
            IFNZ
                EQ16 ed_i, ed_cr
                IFNZ            ; the cursor's row
                    MOVM ed_crow, ed_row
                    LD2 ed_gs, ed_cr
                    SUB
                    ST ed_ccol
                ENDIF
                MOV16 ed_j, ed_i
                DO              ; the characters of the row
                    LD ed_col
                    EQI SCR_COLS
                    BREAKNZ
                    EQ16 ed_j, ed_n
                    BREAKNZ
                    MOV16 ed_t, ed_i
                    MOV16 ed_i, ed_j
                    CALL ed_get
                    ST ed_ch
                    MOV16 ed_i, ed_t
                    LD ed_ch
                    EQI LF
                    BREAKNZ
                    LD ed_ch    ; control codes: '.'
                    LTI $20
                    IFNZ
                        STI ed_ch, '.'
                    ENDIF
                    LD ed_ch
                    OUT
                    INCM ed_col
                    INC16 ed_j
                FOREVER
                CALL ed_nextrow
                ST ed_ex
            ENDIF
            LD ed_col
            LTI SCR_COLS
            IFNZ
                ROUT ESC
                ROUT 'K'
            ENDIF
            INCM ed_row
            EQI ED_ROWS
        WHILEZ
        CALL ed_status
        ROUT ESC                ; the cursor
        ROUT 'Y'
        LD ed_crow
        OUT
        LD ed_ccol
        OUT
        ROUT ESC                ; (on: a prompt may have turned it off)
        ROUT 'C'
        ROUT 3
        RET

; the status row: a message, or name[*] L line/lines C column
ed_status:
        ROUT ESC
        ROUT 'Y'
        ROUT ED_ROWS
        ROUT 0
        LD2 ed_msg, ed_msg+1
        BOR
        IFNZ
            MOVM K_P, ed_msg    ; (flash string: print it raw)
            MOVM K_P+1, ed_msg+1
            DO
                LPMP K_P
                BREAKZ
                OUT
                INC16 K_P
            FOREVER
            STI ed_msg, 0
            STI ed_msg+1, 0
        ELSE
            STI ed_k, 0         ; the name: at most 12 characters (the
            DO                  ; row stays within 31 columns)
                LD ed_k
                ADDI ed_name
                RDX
                BREAKZ
                OUT
                INCM ed_k
                EQI NAME_MAX
            WHILEZ
            LD ed_mod
            IFNZ
                ROUT '*'
            ENDIF
            ROUT ' '
            ROUT 'L'
            MOV16 ed_t, ed_line
            CALL ed_dec16
            ROUT '/'
            MOV16 ed_t, ed_lines
            CALL ed_dec16
            ROUT ' '
            ROUT 'C'
            MOV16 ed_i, ed_gs   ; column = gs - line start + 1
            CALL ed_lstart
            LD2 ed_gs, ed_i
            SUB
            ST ed_t
            LD2 ed_gs, ed_i
            LTU
            PSH
            LD2 ed_gs+1, ed_i+1
            SUB
            POPY
            SUB
            ST ed_t+1
            INC16 ed_t
            CALL ed_dec16
        ENDIF
        ROUT ESC
        ROUT 'K'
        RET

; print ed_t (16 bit) in decimal (raw)
ed_dec16:
        STI ed_pr, 0
        SET16 ed_j, 10000
        CALL .digit
        SET16 ed_j, 1000
        CALL .digit
        SET16 ed_j, 100
        CALL .digit
        SET16 ed_j, 10
        CALL .digit
        LD ed_t
        ADDI '0'
        OUT
        RET
.digit:
        STI ed_ch, '0'
        DO
            LT16 ed_t, ed_j
            BREAKNZ
            LD2 ed_t, ed_j
            LTU
            PSH
            LD2 ed_t, ed_j
            SUB
            ST ed_t
            LD2 ed_t+1, ed_j+1
            SUB
            POPY
            SUB
            ST ed_t+1
            INCM ed_ch
        FOREVER
        LD ed_ch
        EQI '0'
        IFZ
            STI ed_pr, 1
        ENDIF
        LD ed_pr
        IFNZ
            LD ed_ch
            OUT
        ENDIF
        RET

; a prompt on the status row: ed_msg = the prompt text (flash), ed_in =
; the initial text.  Uses the system line editor.  X <- 1 if Enter.
ed_prompt:
        ROUT ESC
        ROUT 'C'
        ROUT 0
        KPUTI ESC               ; (through the console: k_edline edits there)
        KPUTI 'Y'
        KPUTI ED_ROWS
        KPUTI 0
        MOVM K_P, ed_msg
        MOVM K_P+1, ed_msg+1
        KCALL k_puts
        KPUTI ESC
        KPUTI 'K'
        STI ed_msg, 0
        STI ed_msg+1, 0
        STI K_P, ed_in
        STI K_B, ED_IN
        STI K_A, 3              ; no new line, start with ed_in
        KCALL k_edline
        LD K_B
        EQI CR
        RET

; ---- files ---------------------------------------------------------------------------

; load ed_name: the text goes to the end of the buffer (cursor at the start)
ed_load:
        STI K_P, ed_name
        STI K_N, ed_info
        KCALL f_stat
        IFNZ
            EQI E_NOENT
            IFNZ
                EDMSG "new file"
                RET
            ENDIF
            CALL ed_fail
        ENDIF
        LD ed_info+FI_TYPE
        EQI T_DIR
        IFNZ
            STI K_A, E_ISDIR
            CALL ed_fail
        ENDIF
        LD ed_info+FI_SIZE+2    ; must fit
        IFNZ
            J .big
        ENDIF
        LD ed_info+FI_SIZE+1
        PSH
        LDX hi(ED_CAP)
        POPY
        XCH
        LTU                     ; size high < cap high ?
        IFZ
            LD ed_info+FI_SIZE+1
            EQI hi(ED_CAP)
            IFZ
                J .big
            ENDIF
            LD ed_info+FI_SIZE
            GTI lo(ED_CAP)
            IFNZ
                J .big
            ENDIF
        ENDIF
        SET16 ed_ge, ED_CAP     ; ge = CAP - size
        LD2 ed_ge, ed_info+FI_SIZE
        LTU
        PSH
        LD2 ed_ge, ed_info+FI_SIZE
        SUB
        ST ed_ge
        LD2 ed_ge+1, ed_info+FI_SIZE+1
        SUB
        POPY
        SUB
        ST ed_ge+1
        STI K_P, ed_name
        STI K_A, 0
        KCALL f_open
        IFNZ
            CALL ed_fail
        ENDIF
        MOVM ed_h, K_B
        MOV16 ed_p, ed_ge
        DO                      ; read; CR is dropped
            MOVM K_A, ed_h
            KCALL f_getc
            ST ed_v
            LD K_B
            BREAKNZ
            LD ed_v
            EQI CR
            IFNZ
                LD ed_binary
                BZ .next
            ENDIF
            CALL ed_pput
            LD ed_v
            EQI LF
            IFNZ
                INC16 ed_lines
            ENDIF
            INC16 ed_p
.next:
        FOREVER
        MOVM K_A, ed_h
        KCALL f_close
        ; dropped CRs: move the text up so that it ends at CAP
        LD ed_p+1
        EQI hi(ED_CAP)
        IFNZ
            LD ed_p
            EQI lo(ED_CAP)
            IFNZ
                RET
            ENDIF
        ENDIF
        MOV16 ed_t, ed_p        ; source end (exclusive)
        SET16 ed_j, ED_CAP      ; destination end
        DO
            EQ16 ed_t, ed_ge
            BREAKNZ
            DEC16 ed_t
            DEC16 ed_j
            MOV16 ed_p, ed_t
            CALL ed_pget
            ST ed_v
            MOV16 ed_p, ed_j
            CALL ed_pput
        FOREVER
        MOV16 ed_ge, ed_j
        RET
.big:
        KPRINTLN "edit: file too big (6912 bytes)"
        KEXIT 1

; fatal error K_A: print it and exit
ed_fail:
        KPRINT "edit: error "
        KCALL k_putdec
        KNEWLINE
        KEXIT 1

; write the text to ed_name.  X <- 1 if saved
ed_save:
        MOVM K_P, ed_out
        STI K_A, 1
        KCALL f_open
        IFNZ
            EDMSG "cannot write the file"
            CLR
            RET
        ENDIF
        MOVM ed_h, K_B
        CALL ed_len
        STI ed_i, 0
        STI ed_i+1, 0
        DO
            EQ16 ed_i, ed_n
            BREAKNZ
            CALL ed_get
            ST K_B
            MOVM K_A, ed_h
            KCALL f_putc
            IFNZ
                MOVM K_A, ed_h
                KCALL f_close
                EDMSG "disk full!"
                CLR
                RET
            ENDIF
            INC16 ed_i
        FOREVER
        MOVM K_A, ed_h
        KCALL f_close
        IFNZ
            EDMSG "cannot close the file"
            CLR
            RET
        ENDIF
        STI ed_mod, 0
        EDMSG "saved"
        LDX 1
        RET

; save safely (both editors): write the whole file to /.edit.tmp first,
; then delete ed_name and rename the copy to it.  A failed write (a full
; disk) or a RESET while writing leaves the original intact; a RESET
; between the delete and the rename leaves the text in /.edit.tmp.
; X <- 1 if saved
ed_safe:
        SET16 ed_t, ed_temp
        STI ed_k, 0
        DO
            LPMP ed_t
            PSH
            LD ed_k
            ADDI ed_in
            SEL
            CPY
            SEL
            POP
            WRI
            PSH
            INCM ed_k
            INC16 ed_t
            POP
        WHILENZ
        STI K_P, ed_in
        STI K_N, ed_info
        KCALL f_stat
        EQI E_NOENT
        IFZ
            EDMSG "check /.edit.tmp first"
            CLR
            RET
        ENDIF
        STI ed_out, ed_in
        CALL ed_save
        ST ed_f
        STI ed_out, ed_name
        LD ed_f
        IFZ
            STI K_P, ed_in
            KCALL f_delete
            STI ed_mod, 1
            CLR
            RET
        ENDIF
        STI K_P, ed_name
        KCALL f_delete
        IFNZ
            EQI E_NOENT
            BZ .recover
        ENDIF
        STI K_P, ed_in
        STI K_N, ed_name
        KCALL f_rename
        BNZ .recover
        STI ed_mod, 0
        EDMSG "saved"
        LDX 1
        RET
.recover:
        STI ed_mod, 1
        EDMSG "recover /.edit.tmp"
        CLR
        RET
ed_temp:
        .asciz "/.edit.tmp"

; ---- main ---------------------------------------------------------------------------

ed_main:
        STI ed_binary, 0
        J ed_init
hx_main:
        STI ed_binary, 1
        STI hx_mode, 0
        STI hx_half, 0
ed_init:
        STI ed_out, ed_name
        STI K_P, ed_name
        STI K_B, PATH_MAX+1
        KCALL k_getargs
        IFZ
            LD ed_binary
            IFNZ
                KPRINTLN "usage: hexedit file"
            ELSE
                KPRINTLN "usage: edit file"
            ENDIF
            KEXIT 1
        ENDIF
        STI ed_i, 0             ; the name ends at the first space
        DO
            LD ed_i
            ADDI ed_name
            RDX
            BREAKZ
            EQI ' '
            IFNZ
                LD ed_i
                ADDI ed_name
                ZAPX
                BREAK
            ENDIF
            INCM ed_i
        FOREVER
        STI ed_gs, 0            ; empty text, nothing modified
        STI ed_gs+1, 0
        SET16 ed_ge, ED_CAP
        SET16 ed_line, 1
        SET16 ed_lines, 1
        STI ed_top, 0
        STI ed_top+1, 0
        STI ed_mod, 0
        STI ed_qarm, 0
        STI ed_want, 0
        STI ed_msg, 0
        STI ed_msg+1, 0
        STI ed_pat, 0
        CALL ed_load
        LD ed_binary
        BNZ hx_loop
        STI ed_mod, 0
        ROUT ESC                ; the cursor: shown, blinking
        ROUT 'C'
        ROUT 3
        ROUT FF
ed_loop:
        CALL ed_show
        INP
        ST ed_ch
        LD ed_ch                ; any key but q disarms the quit warning
        EQI ESC
        IFZ
            STI ed_qarm, 0
        ENDIF
        LD ed_ch
        EQI ESC
        BNZ ed_menu
        LD ed_ch
        EQI KEY_LEFT
        IFNZ
            CALL ed_left
            J ed_col0
        ENDIF
        LD ed_ch
        EQI KEY_RIGHT
        IFNZ
            CALL ed_right
            J ed_col0
        ENDIF
        LD ed_ch
        EQI KEY_UP
        IFNZ
            STI ed_dir, 0
            CALL ed_updown
            JP ed_loop
        ENDIF
        LD ed_ch
        EQI KEY_DOWN
        IFNZ
            STI ed_dir, 1
            CALL ed_updown
            JP ed_loop
        ENDIF
        LD ed_ch
        EQI KEY_PGUP
        IFNZ
            STI ed_row, ED_ROWS
            STI ed_dir, 0
            DO
                CALL ed_updown
                DECM ed_row
            WHILENZ
            JP ed_loop
        ENDIF
        LD ed_ch
        EQI KEY_PGDN
        IFNZ
            STI ed_row, ED_ROWS
            STI ed_dir, 1
            DO
                CALL ed_updown
                DECM ed_row
            WHILENZ
            JP ed_loop
        ENDIF
        LD ed_ch
        EQI KEY_HOME
        IFNZ
            MOV16 ed_i, ed_gs
            CALL ed_lstart
            MOV16 ed_t, ed_i
            CALL ed_moveto
            J ed_col0
        ENDIF
        LD ed_ch
        EQI KEY_END
        IFNZ
            DO
                CALL ed_len
                EQ16 ed_gs, ed_n
                BREAKNZ
                MOV16 ed_i, ed_gs
                CALL ed_get
                EQI LF
                BREAKNZ
                CALL ed_right
            FOREVER
            J ed_col0
        ENDIF
        LD ed_ch
        EQI BS
        IFNZ
            CALL ed_backspace
            J ed_col0
        ENDIF
        LD ed_ch
        EQI KEY_DEL
        IFNZ
            CALL ed_delete
            J ed_col0
        ENDIF
        LD ed_ch
        EQI CR
        IFNZ
            STI ed_ch, LF
            CALL ed_insert
            J ed_col0
        ENDIF
        LD ed_ch
        EQI TAB
        IFNZ                    ; spaces to the next multiple of 8
            DO
                EQ16 ed_gs, ed_ge
                BREAKNZ         ; full
                STI ed_ch, ' '
                CALL ed_insert
                MOV16 ed_i, ed_gs
                CALL ed_lstart
                LD2 ed_gs, ed_i
                SUB
                ANDI 7
            WHILENZ
            J ed_col0
        ENDIF
        LD ed_ch                ; other control codes: ignored
        LTI $20
        BNZ ed_loop
        CALL ed_insert
ed_col0:                        ; remember the column for Up / Down
        MOV16 ed_i, ed_gs
        CALL ed_rowstart
        LD2 ed_gs, ed_i
        SUB
        ST ed_want
        JP ed_loop

; ESC: the command row
ed_menu:
        ROUT ESC
        ROUT 'C'
        ROUT 0
        ROUT ESC
        ROUT 'Y'
        ROUT ED_ROWS
        ROUT 0
        STI K_P, lo(.text)      ; (raw)
        STI K_P+1, hi(.text)
        DO
            LPMP K_P
            BREAKZ
            OUT
            INC16 K_P
        FOREVER
        ROUT ESC
        ROUT 'K'
        INP
        ST ed_ch
        ORI $20
        ST ed_ch
        EQI 's'
        IFNZ
            CALL ed_safe
            JP ed_loop
        ENDIF
        LD ed_ch
        EQI 'x'
        IFNZ
            CALL ed_safe
            BNZ ed_exit
            JP ed_loop
        ENDIF
        LD ed_ch
        EQI 'q'
        IFNZ
            LD ed_mod
            BZ ed_exit
            LD ed_qarm
            BNZ ed_exit
            STI ed_qarm, 1
            EDMSG "unsaved! ESC q again = discard"
            JP ed_loop
        ENDIF
        STI ed_qarm, 0
        LD ed_ch
        EQI 'w'
        IFNZ
            STI ed_i, 0         ; the prompt starts with the name
            DO
                LD ed_i
                ADDI ed_name
                RDX
                PSH
                LD ed_i
                ADDI ed_in
                SEL
                CPY
                SEL
                POP
                WRI
                BREAKZ
                INCM ed_i
                EQI ED_IN
            WHILEZ
            STI ed_in+ED_IN, 0
            EDMSG "save as: "
            CALL ed_prompt
            BZ ed_loop
            LD ed_in
            BZ ed_loop
            STI ed_i, 0
            DO
                LD ed_i
                ADDI ed_in
                RDX
                PSH
                LD ed_i
                ADDI ed_name
                SEL
                CPY
                SEL
                POP
                WRI
                BREAKZ
                INCM ed_i
            FOREVER
            CALL ed_safe
            JP ed_loop
        ENDIF
        LD ed_ch
        EQI 'f'
        IFNZ
            STI ed_in, 0
            EDMSG "find: "
            CALL ed_prompt
            BZ ed_loop
            LD ed_in
            BZ ed_loop
            STI ed_i, 0         ; ed_pat <- ed_in
            DO
                LD ed_i
                ADDI ed_in
                RDX
                PSH
                LD ed_i
                ADDI ed_pat
                SEL
                CPY
                SEL
                POP
                WRI
                BREAKZ
                INCM ed_i
            FOREVER
            CALL ed_find
            JP ed_loop
        ENDIF
        LD ed_ch
        EQI 'n'
        IFNZ
            LD ed_pat
            BZ ed_loop
            CALL ed_find
            JP ed_loop
        ENDIF
        LD ed_ch
        EQI 'g'
        IFNZ
            STI ed_in, 0
            EDMSG "line: "
            CALL ed_prompt
            BZ ed_loop
            CALL ed_goto
            JP ed_loop
        ENDIF
        LD ed_ch
        EQI 'h'
        IFNZ
            CALL ed_help
        ENDIF
        JP ed_loop
.text:  .asciz "ESC: s:save w:as x q f n g h"

ed_exit:
        ROUT ESC                ; cursor off; clear the prompt row in the
        ROUT 'C'                ; console's copy too (the shell's screen
        ROUT 0                  ; is redrawn from it)
        KPUTI ESC
        KPUTI 'Y'
        KPUTI ED_ROWS
        KPUTI 0
        KPUTI ESC
        KPUTI 'K'
        KEXIT 0

; find ed_pat after the cursor (wrapping around)
ed_find:
        CALL ed_len
        MOV16 ed_t, ed_gs       ; start: cursor + 1
        MOV16 ed_j, ed_n        ; positions to try
        DO
            LD2 ed_j, ed_j+1
            BOR
            BREAKZ
            DEC16 ed_j
            INC16 ed_t
            EQ16 ed_t, ed_n     ; wrap
            IFNZ
                STI ed_t, 0
                STI ed_t+1, 0
            ENDIF
            MOV16 ed_i, ed_t    ; compare ed_pat at ed_t
            STI ed_k, 0
            DO
                LD ed_k
                ADDI ed_pat
                RDX
                BREAKZ          ; all matched
                ST ed_v
                EQ16 ed_i, ed_n
                IFNZ
                    STI ed_v, 0
                    BREAK
                ENDIF
                CALL ed_get
                PSH
                LD ed_v
                POPY
                EQU
                IFZ
                    STI ed_v, 0
                    BREAK
                ENDIF
                INC16 ed_i
                INCM ed_k
            FOREVER
            LD ed_k             ; matched if the pattern ended
            ADDI ed_pat
            RDX
            IFZ
                CALL ed_moveto  ; (ed_t)
                RET
            ENDIF
        FOREVER
        EDMSG "not found"
        RET

; go to the line number in ed_in
ed_goto:
        STI ed_t, 0
        STI ed_t+1, 0
        STI ed_k, 0
        DO                      ; ed_t = number
            LD ed_k
            ADDI ed_in
            RDX
            SUBI '0'
            ST ed_v
            LTI 10
            BREAKZ
            MOV16 ed_j, ed_t    ; t = t*10 + v
            LDX 9
            PSH
            DO
                LD2 ed_t, ed_j
                ADD
                ST ed_t
                LD2 ed_t, ed_j
                LTU
                PSH
                LD2 ed_t+1, ed_j+1
                ADD
                POPY
                ADD
                ST ed_t+1
                POP
                DEC
                PSH
            WHILENZ
            POP
            LD2 ed_t, ed_v
            ADD
            ST ed_t
            LD2 ed_t, ed_v
            LTU
            PSH
            LD ed_t+1
            POPY
            ADD
            ST ed_t+1
            INCM ed_k
        FOREVER
        LD2 ed_t, ed_t+1        ; line 0 -> 1
        BOR
        IFZ
            STI ed_t, 1
        ENDIF
        STI ed_i, 0             ; to the start, then down line by line
        STI ed_i+1, 0
        MOV16 ed_j, ed_t
        MOV16 ed_t, ed_i
        CALL ed_moveto
        DO
            DEC16 ed_j
            LD2 ed_j, ed_j+1
            BOR
            BREAKZ
            DO                  ; past the next LF
                CALL ed_len
                EQ16 ed_gs, ed_n
                IFNZ
                    RET
                ENDIF
                MOV16 ed_i, ed_gs
                CALL ed_get
                PSH
                CALL ed_right
                POP
                EQI LF
            WHILEZ
        FOREVER
        RET

ed_help:
        ROUT FF
        STI K_P, lo(.text)
        STI K_P+1, hi(.text)
        DO
            LPMP K_P
            BREAKZ
            OUT
            INC16 K_P
        FOREVER
        INP
        ROUT FF
        RET
.text:  .ascii "type to insert; Enter, Tab,\n"
        .ascii "Backspace, Del; arrows, Home,\n"
        .ascii "End, PgUp, PgDn move.\n"
        .ascii "ESC, then: s save  w save as\n"
        .ascii "x save+quit  q quit (twice:\n"
        .ascii "discard)  f find  n next\n"
        .ascii "g go to line  h this help\n"
        .asciz "-- any key --"
