; ============================================================================
; view.asm - the full-screen viewer (more / view / cat / xd, and the long
; output of shell commands)
;
;   rows 0-6   the content: text wrapped at 32 columns, or a hex dump
;              (8 bytes per row: offset, hex bytes, characters)
;   row 7      status: name, rows shown / total, keys
;   keys       Up/Down one row, PgUp/PgDn (or Space) one page, Home/End,
;              q or Esc: back to the shell
;
; Sources: an open file (f_seek / f_getc), installed page-0 code, or capture
; (RAM banks 2-41).  For text, the start of every 8th row (later every
; 16th, 32nd ... when the index fills up) is kept in RAM banks 42-55, so
; moving up only rescans a few rows, and the file is read only as far as
; it has been shown.  The viewer draws with raw OUT: the console's copy of
; the shell screen is untouched and is redrawn on exit.
; ============================================================================

VW_IDX   = 42                   ; index banks 42..55
VW_MAXCK = 14*128/3             ; 597 checkpoints of 3 bytes
VW_ROWS  = 7                    ; content rows

        .pool view
        .var vw_h               ; file handle, $FF = capture buffer
        .var vw_flags           ; bit 0 hex, bit 1 print inline if it fits
        .var vw_hex
        .var vw_sink            ; 0 raw OUT, 1 through the console
        .var vw_len, 3          ; content length
        .var vw_pos, 3          ; read position
        .var vw_fpos, 3         ; where the file handle is
        .var vw_top, 2          ; first row shown
        .var vw_r, 2            ; a row number
        .var vw_total, 2        ; rows (once vw_known)
        .var vw_known
        .var vw_sh              ; checkpoint spacing: 1 << vw_sh rows
        .var vw_nck, 2          ; checkpoints stored
        .var vw_srow, 2         ; furthest row start known ...
        .var vw_spos, 3         ; ... and its position
        .var vw_title, NAME_MAX+1
        .var vw_col
        .var vw_ch
        .var vw_o               ; byte for vw_out
        .var vw_draw            ; vw_row: 1 = show the row
        .var vw_i, 2
        .var vw_t, 2
        .var vw_n
        .var vw_ex              ; the next row exists
        .var vw_k               ; page loops
        .var vw_buf, 8          ; hex row bytes
        .var vw_z, 3            ; 24-bit scratch
        .var vw_d, 2            ; vw_thin: destination ...
        .var vw_s, 2            ; ... and source checkpoint
        .var vw_ca              ; banked access: address ...
        .var vw_cb              ; ... and bank
        .var vw_base, 2         ; flash base (read-only OS browsing)
        .var vw_origin, 2       ; displayed code address (G8 header / flash)
        .var vw_skip            ; file header bytes omitted from disassembly
        .var vw_size            ; decoded instruction size: 1 or 2
        .var vw_ret, 2          ; vw_outi: its return address
        .var vw_err             ; E_IO once a read found the file damaged
        .pool main

.macro VOUT                     ; output X (raw or through the console)
        ST vw_o
        CALL vw_out
.endm

.macro VOUTI c                  ; output the constant c
        CALL vw_outi
        .db \c
.endm

; ---- entry from the shell ---------------------------------------------------
;   K_A = file handle ($FF: the capture buffer), K_B = flags (bit 0 hex,
;   bit 1 inline, bit 2 disassembly, bit 3 flash), K_N + K_P (high byte) =
;   length, K_T0 = title (RAM address in the shell's bank).
;   For flash, K_P is the base and K_N is the 16-bit length.
;   Returns with BANK = SH_BANK and K_A = E_IO if the file is damaged
;   (a read of it failed), else 0.
vw_start:
        LDX VIEW_BANK
        SBK
        STI vw_err, 0
        MOVM vw_h, K_A
        MOVM vw_flags, K_B
        ANDI 1
        ST vw_hex
        MOVM vw_len, K_N
        MOVM vw_len+1, K_N+1
        MOVM vw_len+2, K_P
        STI vw_base, 0
        STI vw_base+1, 0
        STI vw_origin, 0
        STI vw_origin+1, 0
        STI vw_skip, 0
        LD vw_flags
        ANDI 8
        IFNZ
            MOVM vw_base, K_P
            MOVM vw_base+1, K_P+1
            MOVM vw_origin, K_P
            MOVM vw_origin+1, K_P+1
            STI vw_len+2, 0
        ENDIF
        STI K_T1, 0             ; the title (up to 12 characters)
        DO
            LD K_T1
            EQI NAME_MAX
            BREAKNZ
            LDX SH_BANK
            SBK
            LD2 K_T0, K_T1
            ADD
            RDX
            PSH
            LDX VIEW_BANK
            SBK
            LD K_T1
            ADDI vw_title
            SEL
            CPY
            SEL
            POP
            WRI
            BREAKZ
            INCM K_T1
        FOREVER
        LD K_T1
        ADDI vw_title
        ZAPX
        LD vw_flags
        ANDI 12
        EQI 4
        IFNZ
            CALL vw_exeheader
        ENDIF
        STI vw_sink, 0          ; the row index: row 0 at position 0
        STI vw_fpos, $FF        ; (file position unknown)
        STI vw_sh, 3
        STI vw_nck, 1
        STI vw_nck+1, 0
        STI vw_srow, 0
        STI vw_srow+1, 0
        STI vw_spos, 0
        STI vw_spos+1, 0
        STI vw_spos+2, 0
        STI vw_known, 0
        STI vw_i, 0
        STI vw_i+1, 0
        CALL vw_ckstore         ; checkpoint 0 = vw_spos = 0
        LD2 vw_len, vw_len+1    ; empty: one (empty) row
        BOR
        PSH
        LD vw_len+2
        POPY
        BOR
        IFZ
            STI vw_known, 1
            STI vw_total, 1
            STI vw_total+1, 0
        ENDIF
        LD vw_hex
        IFNZ                    ; hex: rows = max(1, (len + 7) / 8)
            LD vw_len           ; vw_z = len + 7
            ADDI 7
            ST vw_z
            LTI 7
            PSH
            LD vw_len+1
            POPY
            ADD
            ST vw_z+1
            ISZ                 ; carry into the top byte: the middle
            PSH                 ; byte wrapped to 0 while adding a carry
            LD vw_z
            LTI 7               ; (only then was there a carry in)
            POPY
            AND
            PSH
            LD vw_len+2
            POPY
            ADD
            ST vw_z+2
            CALL vw_shr24
            CALL vw_shr24
            CALL vw_shr24
            MOVM vw_total, vw_z
            MOVM vw_total+1, vw_z+1
            LD2 vw_total, vw_total+1
            BOR
            IFZ
                STI vw_total, 1
            ENDIF
            STI vw_known, 1
        ENDIF
        LD vw_flags             ; inline when it fits?
        ANDI 2
        IFNZ
            STI vw_r, VW_ROWS
            STI vw_r+1, 0
            CALL vw_seekrow
            IFZ
                CALL vw_inline
                J vw_done
            ENDIF
        ENDIF
        LD vw_h                 ; captured output (RAM): count its rows
        EQI $FF                 ; now, files only as far as they are read
        IFNZ
            STI vw_r, $FF
            STI vw_r+1, $FF
            CALL vw_seekrow
        ENDIF
        STI vw_top, 0
        STI vw_top+1, 0
        DO
            CALL vw_screen
            INP
            ST vw_ch
            EQI 'q'
            BREAKNZ
            LD vw_ch
            EQI 'Q'
            BREAKNZ
            LD vw_ch
            EQI ESC
            BREAKNZ
            LD vw_ch
            EQI KEY_DOWN
            IFNZ
                CALL vw_down
                J .next
            ENDIF
            LD vw_ch
            EQI CR
            IFNZ
                CALL vw_down
                J .next
            ENDIF
            LD vw_ch
            EQI KEY_UP
            IFNZ
                CALL vw_up
                J .next
            ENDIF
            LD vw_ch
            EQI KEY_PGDN
            PSH
            LD vw_ch
            EQI ' '
            POPY
            BOR
            IFNZ
                STI vw_k, VW_ROWS
                DO
                    CALL vw_down
                    DECM vw_k
                WHILENZ
                J .next
            ENDIF
            LD vw_ch
            EQI KEY_PGUP
            IFNZ
                STI vw_k, VW_ROWS
                DO
                    CALL vw_up
                    DECM vw_k
                WHILENZ
                J .next
            ENDIF
            LD vw_ch
            EQI KEY_HOME
            IFNZ
                STI vw_top, 0
                STI vw_top+1, 0
                J .next
            ENDIF
            LD vw_ch
            EQI KEY_END
            IFNZ                ; learn the number of rows, show the last
                STI vw_r, $FF
                STI vw_r+1, $FF
                CALL vw_seekrow
                MOVM vw_top, vw_total
                MOVM vw_top+1, vw_total+1
                STI vw_k, VW_ROWS
                DO
                    CALL vw_up
                    DECM vw_k
                WHILENZ
                J .next
            ENDIF
.next:
        FOREVER
        LDX CON_BANK            ; back to the shell screen
        SBK
        CALL con_redraw
vw_done:
        MOVM K_A, vw_err
        LDX SH_BANK
        SBK
        RET

; ---- helpers ----------------------------------------------------------------

; output the byte that follows the CALL (VOUTI), and return after it
vw_outi:
        SAVERET vw_ret
        LD2 vw_ret+1, vw_ret
        LPM                     ; (PAGE is 0 in the viewer)
        ST vw_o
        INC16 vw_ret
        LD vw_ret+1
        PSH
        LD vw_ret
        PSH
vw_out:
        LD vw_sink
        IFNZ
            MOVM K_A, vw_o
            J k_putc
        ENDIF
        LD vw_o
        OUT
        RET

vw_shr24:                       ; vw_z >>= 1
        LD vw_z
        SHR
        PSH
        LD vw_z+1
        BTS
        ROR
        POPY
        BOR
        ST vw_z
        LD vw_z+1
        SHR
        PSH
        LD vw_z+2
        BTS
        ROR
        POPY
        BOR
        ST vw_z+1
        LD vw_z+2
        SHR
        ST vw_z+2
        RET

; X <- 1 if vw_pos >= vw_len
vw_eof:
        LD2 vw_pos+2, vw_len+2
        EQU
        IFZ
            LD2 vw_pos+2, vw_len+2
            XCH
            LTU
            RET
        ENDIF
        LD2 vw_pos+1, vw_len+1
        EQU
        IFZ
            LD2 vw_pos+1, vw_len+1
            XCH
            LTU
            RET
        ENDIF
        LD2 vw_pos, vw_len
        LTU
        NOTB
        RET

vw_inc:                         ; vw_pos++
        INCM vw_pos
        IFZ
            INCM vw_pos+1
            IFZ
                INCM vw_pos+2
            ENDIF
        ENDIF
        RET

vw_unget:                       ; vw_pos--
        LD vw_pos
        IFZ
            LD vw_pos+1
            IFZ
                DECM vw_pos+2
            ENDIF
            DECM vw_pos+1
        ENDIF
        DECM vw_pos
        RET

; X <- RAM[vw_ca] in bank vw_cb
vw_bget:
        LD vw_ca
        PSH
        LD vw_cb
        SBK
        POP
        RDX
        PSH
        LDX VIEW_BANK
        SBK
        POP
        RET

; RAM[vw_ca] in bank vw_cb <- vw_o
vw_bput:
        LD vw_o
        PSH
        LD vw_ca
        PSH
        LD vw_cb
        SBK
        POPY
        POP
        WRI
        LDX VIEW_BANK
        SBK
        RET

; X <- the byte at vw_pos; vw_pos++ (the caller checks vw_eof first)
vw_get:
        LD vw_flags
        ANDI 8
        IFNZ
            LD2 vw_base, vw_pos
            ADD
            ST vw_ca
            LD2 vw_ca, vw_base
            LTU
            PSH
            LD2 vw_base+1, vw_pos+1
            ADD
            POPY
            ADD
            ST vw_cb
            LD2 vw_cb, vw_ca
            LPM
            PSH
            CALL vw_inc
            POP
            RET
        ENDIF
        LD vw_h
        EQI $FF
        IFNZ                    ; the capture buffer (banks 2..41)
            LD vw_pos
            ORI $80
            ST vw_ca
            LD vw_pos
            ROL
            BTS
            PSH
            LD vw_pos+1
            DBL
            POPY
            BOR
            ADDI CAP_BANK
            ST vw_cb
            CALL vw_bget
            PSH
            CALL vw_inc
            POP
            RET
        ENDIF
        LD2 vw_fpos, vw_pos     ; a file: seek unless it is already there
        EQU
        PSH
        LD2 vw_fpos+1, vw_pos+1
        EQU
        POPY
        AND
        PSH
        LD2 vw_fpos+2, vw_pos+2
        EQU
        POPY
        AND
        IFZ
            MOVM K_A, vw_h
            MOVM K_N, vw_pos
            MOVM K_N+1, vw_pos+1
            MOVM K_B, vw_pos+2
            LD2 K_N, vw_skip
            ADD
            ST K_N
            LTI 4               ; header is either zero or four bytes
            IFNZ
                LD vw_skip
                IFNZ
                    INCM K_N+1
                    IFZ
                        INCM K_B
                    ENDIF
                ENDIF
            ENDIF
            CALL f_seek
        ENDIF
        MOVM K_A, vw_h
        CALL f_getc
        PSH
        LD K_B                  ; a damaged file: say so at the end
        EQI E_IO
        IFNZ
            ST vw_err           ; (X = 1: a non-zero mark)
        ENDIF
        CALL vw_inc
        MOVM vw_fpos, vw_pos
        MOVM vw_fpos+1, vw_pos+1
        MOVM vw_fpos+2, vw_pos+2
        POP
        RET

; G8 files show only their code, using the header's load address.
vw_exeheader:
        LD2 vw_len+1, vw_len+2
        BOR
        IFZ
            LD vw_len
            LTI 4
            IFNZ
                RET
            ENDIF
        ENDIF
        MOVM K_A, vw_h
        STI K_N, 0
        STI K_N+1, 0
        STI K_B, 0
        CALL f_seek
        STI vw_col, 0
        DO
            MOVM K_A, vw_h
            CALL f_getc
            PSH
            LD K_B
            IFNZ
                POP
                RET
            ENDIF
            LD vw_col
            ADDI vw_buf
            SEL
            CPY
            SEL
            POP
            WRI
            INCM vw_col
            EQI 4
        WHILEZ
        LD vw_buf
        EQI 'G'
        IFZ
            RET
        ENDIF
        LD vw_buf+1
        EQI '8'
        IFZ
            RET
        ENDIF
        STI vw_skip, 4
        MOVM vw_origin, vw_buf+2
        MOVM vw_origin+1, vw_buf+3
        LD vw_len
        LTI 4
        PSH
        LD vw_len
        SUBI 4
        ST vw_len
        POP
        IFNZ
            LD vw_len+1
            IFZ
                DECM vw_len+2
            ENDIF
            DECM vw_len+1
        ENDIF
        RET

; Decode real ISA instructions, one row each; invalid/truncated bytes use .db.
vw_disrow:
        CALL vw_eof
        IFNZ
            LD vw_draw
            IFNZ
                VOUTI ESC
                VOUTI 'K'
            ENDIF
            RET
        ENDIF
        MOVM vw_z+2, vw_pos+2
        LD2 vw_pos, vw_origin
        ADD
        ST vw_z
        LD2 vw_z, vw_origin
        LTU
        PSH
        LD2 vw_pos+1, vw_origin+1
        ADD
        POPY
        ADD
        ST vw_z+1
        CALL vw_get
        ST vw_buf
        STI vw_size, 1
        STI vw_buf+2, 0
        LD vw_buf
        LTI DX_COUNT
        IFZ
            STI vw_buf+2, 1
        ELSE
            LD vw_buf
            EQI $2A
            PSH
            LD vw_buf
            EQI $2B
            POPY
            BOR
            PSH
            LD vw_buf
            EQI $36
            POPY
            BOR
            PSH
            LD vw_buf
            EQI $3D
            POPY
            BOR
            IFNZ
                CALL vw_eof
                IFNZ
                    STI vw_buf+2, 1
                ELSE
                    CALL vw_get
                    ST vw_buf+1
                    STI vw_size, 2
                ENDIF
            ENDIF
        ENDIF
        LD vw_draw
        IFZ
            RET
        ENDIF
        MOVM vw_ch, vw_z+2
        CALL vw_dig1
        MOVM vw_ch, vw_z+1
        CALL vw_dig2
        MOVM vw_ch, vw_z
        CALL vw_dig2
        VOUTI ' '
        MOVM vw_ch, vw_buf
        CALL vw_dig2
        VOUTI ' '
        LD vw_size
        EQI 2
        IFNZ
            MOVM vw_ch, vw_buf+1
            CALL vw_dig2
        ELSE
            VOUTI ' '
            VOUTI ' '
        ENDIF
        VOUTI ' '
        VOUTI ' '
        LD vw_buf+2
        IFNZ
            VOUTI '.'
            VOUTI 'd'
            VOUTI 'b'
            VOUTI ' '
            VOUTI '$'
            MOVM vw_ch, vw_buf
            CALL vw_dig2
        ELSE
            LD vw_buf
            DBL
            PSH
            LD vw_buf
            POPY
            ADD
            ST vw_ca
            STI vw_cb, hi(dx_mnems)
            STI vw_col, 3
            DO
                LD2 vw_cb, vw_ca
                LPM
                VOUT
                INCM vw_ca
                DECM vw_col
            WHILENZ
            LD vw_size
            EQI 2
            IFNZ
                VOUTI ' '
                VOUTI '$'
                MOVM vw_ch, vw_buf+1
                CALL vw_dig2
            ENDIF
        ENDIF
        VOUTI ESC
        VOUTI 'K'
        RET

; X, vw_ch <- vw_ch as text shows it: TAB a space, CR nothing (0, which the
; console ignores), other control codes and $7F-$FF '.'
vw_safe:
        LD vw_ch
        EQI CR
        IFNZ
            CLR
            ST vw_ch
            RET
        ENDIF
        LD vw_ch
        EQI TAB
        IFNZ
            STI vw_ch, ' '
        ENDIF
        LD vw_ch
        LTI $20
        PSH
        LD vw_ch
        GTI $7E
        POPY
        BOR
        IFNZ
            STI vw_ch, '.'
        ENDIF
        LD vw_ch
        RET

; a text row from vw_pos (shown when vw_draw = 1): up to 32 characters,
; ended by LF (consumed) or the end; a full row swallows a directly
; following LF.  vw_pos ends at the next row's start.
vw_row:
        LD vw_flags
        ANDI 4
        BNZ vw_disrow
        STI vw_col, 0
        DO
            CALL vw_eof
            BREAKNZ
            CALL vw_get
            ST vw_ch
            EQI LF
            BREAKNZ
            LD vw_ch
            EQI CR
            BNZ .next           ; CR: not shown
            LD vw_draw
            IFNZ
                CALL vw_safe
                VOUT
            ENDIF
            INCM vw_col
            EQI SCR_COLS
            IFNZ                ; full row: a following LF belongs to it
                CALL vw_eof
                IFZ
                    CALL vw_get
                    EQI LF
                    IFZ
                        CALL vw_unget
                    ENDIF
                ENDIF
                BREAK
            ENDIF
.next:
        FOREVER
        LD vw_draw
        IFNZ
            LD vw_col
            LTI SCR_COLS
            IFNZ
                VOUTI ESC
                VOUTI 'K'
            ENDIF
        ENDIF
        RET

; a hex row at vw_pos (a multiple of 8): "ooooo hhhhhhhhhhhhhhhh cccccccc"
vw_hexrow:
        MOVM vw_ch, vw_pos+2    ; offset: 5 hex digits
        CALL vw_dig1
        MOVM vw_ch, vw_pos+1
        CALL vw_dig2
        MOVM vw_ch, vw_pos
        CALL vw_dig2
        VOUTI ' '
        STI vw_n, 0             ; read up to 8 bytes
        DO
            LD vw_n
            EQI 8
            BREAKNZ
            CALL vw_eof
            BREAKNZ
            CALL vw_get
            PSH
            LD vw_n
            ADDI vw_buf
            SEL
            CPY
            SEL
            POP
            WRI
            INCM vw_n
        FOREVER
        STI vw_col, 0
        DO
            LD vw_col
            EQI 8
            BREAKNZ
            LD2 vw_col, vw_n
            LTU
            IFNZ
                LD vw_col
                ADDI vw_buf
                RDX
                ST vw_ch
                CALL vw_dig2
            ELSE
                VOUTI ' '
                VOUTI ' '
            ENDIF
            INCM vw_col
        FOREVER
        VOUTI ' '
        STI vw_col, 0
        DO
            LD2 vw_col, vw_n
            EQU
            BREAKNZ
            LD vw_col
            ADDI vw_buf
            RDX
            ST vw_ch
            LTI $20
            PSH
            LD vw_ch
            GTI $7E
            POPY
            BOR
            IFNZ
                STI vw_ch, '.'
            ENDIF
            LD vw_ch
            VOUT
            INCM vw_col
        FOREVER
        VOUTI ESC
        VOUTI 'K'
        RET

vw_dig2:                        ; vw_ch as two hex digits
        LD vw_ch
        SWN
        ST vw_o
        CALL vw_digo
        J vw_dig1
vw_dig1:                        ; the low nibble of vw_ch
        MOVM vw_o, vw_ch
vw_digo:                        ; the low nibble of vw_o
        LD vw_o
        ANDI $0F
        ADDI '0'
        ST vw_o
        LTI '9'+1
        IFZ
            LD vw_o
            ADDI 7
            ST vw_o
        ENDIF
        J vw_out

; print vw_t (16 bit) in decimal; vw_col counts the characters
vw_dec16:
        STI vw_n, 0             ; a digit printed already
        SET16 vw_i, 10000
        CALL .digit
        SET16 vw_i, 1000
        CALL .digit
        SET16 vw_i, 100
        CALL .digit
        SET16 vw_i, 10
        CALL .digit
        LD vw_t
        ADDI '0'
        VOUT
        INCM vw_col
        RET
.digit:
        STI vw_ch, '0'
        DO
            LD2 vw_t+1, vw_i+1  ; t < i ?
            LTU
            BREAKNZ
            LD2 vw_t+1, vw_i+1
            EQU
            IFNZ
                LD2 vw_t, vw_i
                LTU
                BREAKNZ
            ENDIF
            LD2 vw_t, vw_i      ; t -= i
            LTU
            PSH
            LD2 vw_t, vw_i
            SUB
            ST vw_t
            LD2 vw_t+1, vw_i+1
            SUB
            POPY
            SUB
            ST vw_t+1
            INCM vw_ch
        FOREVER
        LD vw_ch
        EQI '0'
        IFZ
            STI vw_n, 1
        ENDIF
        LD vw_n
        IFNZ
            LD vw_ch
            VOUT
            INCM vw_col
        ENDIF
        RET

; ---- the row index -----------------------------------------------------------

; vw_ca, vw_cb <- address and bank of index byte vw_t (16 bit)
vw_ixaddr:
        LD vw_t
        ORI $80
        ST vw_ca
        LD vw_t
        ROL
        BTS
        PSH
        LD vw_t+1
        DBL
        POPY
        BOR
        ADDI VW_IDX
        ST vw_cb
        RET

; vw_t <- 3 * vw_i
vw_ix3:
        LD vw_i                 ; 2i
        DBL
        ST vw_t
        LD vw_i
        ROL
        BTS
        PSH
        LD vw_i+1
        DBL
        POPY
        BOR
        ST vw_t+1
        LD2 vw_t, vw_i          ; + i
        ADD
        ST vw_t
        LD2 vw_t, vw_i
        LTU
        PSH
        LD2 vw_t+1, vw_i+1
        ADD
        POPY
        ADD
        ST vw_t+1
        RET

vw_tinc:                        ; vw_t++
        INCM vw_t
        IFZ
            INCM vw_t+1
        ENDIF
        RET

; checkpoint vw_i <- vw_spos
vw_ckstore:
        CALL vw_ix3
        CALL vw_ixaddr
        MOVM vw_o, vw_spos
        CALL vw_bput
        CALL vw_tinc
        CALL vw_ixaddr
        MOVM vw_o, vw_spos+1
        CALL vw_bput
        CALL vw_tinc
        CALL vw_ixaddr
        MOVM vw_o, vw_spos+2
        J vw_bput

; vw_pos <- checkpoint vw_i
vw_ckload:
        CALL vw_ix3
        CALL vw_ixaddr
        CALL vw_bget
        ST vw_pos
        CALL vw_tinc
        CALL vw_ixaddr
        CALL vw_bget
        ST vw_pos+1
        CALL vw_tinc
        CALL vw_ixaddr
        CALL vw_bget
        ST vw_pos+2
        RET

; X <- 1 if vw_srow < vw_r
vw_behind:
        LD2 vw_srow+1, vw_r+1
        EQU
        IFZ
            LD2 vw_srow+1, vw_r+1
            LTU
            RET
        ENDIF
        LD2 vw_srow, vw_r
        LTU
        RET

; learn row starts until vw_srow >= vw_r or the end (vw_known)
vw_extend:
        MOVM vw_pos, vw_spos
        MOVM vw_pos+1, vw_spos+1
        MOVM vw_pos+2, vw_spos+2
        DO
            CALL vw_behind
            BREAKZ
            LD vw_known
            BREAKNZ
            STI vw_draw, 0
            CALL vw_row
            CALL vw_eof
            IFNZ                ; row vw_srow was the last one
                MOVM vw_total, vw_srow
                MOVM vw_total+1, vw_srow+1
                INCM vw_total
                IFZ
                    INCM vw_total+1
                ENDIF
                STI vw_known, 1
                BREAK
            ENDIF
            INCM vw_srow
            IFZ
                INCM vw_srow+1
            ENDIF
            MOVM vw_spos, vw_pos
            MOVM vw_spos+1, vw_pos+1
            MOVM vw_spos+2, vw_pos+2
            CALL vw_checkpoint
        FOREVER
        RET

; vw_srow starts a checkpoint interval: store it (thin the index first
; when it is full)
vw_checkpoint:
        DO
            MOVM vw_i, vw_srow  ; vw_i = srow >> sh, low bits must be 0
            MOVM vw_i+1, vw_srow+1
            MOVM vw_n, vw_sh
            STI vw_ch, 0        ; OR of the bits shifted out
            DO
                LD vw_n
                BREAKZ
                LD vw_i
                BTS
                PSH
                LD vw_ch
                POPY
                BOR
                ST vw_ch
                LD vw_i         ; vw_i >>= 1
                SHR
                PSH
                LD vw_i+1
                BTS
                ROR
                POPY
                BOR
                ST vw_i
                LD vw_i+1
                SHR
                ST vw_i+1
                DECM vw_n
            FOREVER
            LD vw_ch
            IFNZ
                RET             ; not a checkpoint row
            ENDIF
            LD2 vw_i, vw_nck    ; must be the next one
            EQU
            PSH
            LD2 vw_i+1, vw_nck+1
            EQU
            POPY
            AND
            IFZ
                RET
            ENDIF
            LD vw_nck+1         ; full?
            EQI hi(VW_MAXCK)
            IFZ
                J .store
            ENDIF
            LD vw_nck
            EQI lo(VW_MAXCK)
            IFZ
                J .store
            ENDIF
            CALL vw_thin
        FOREVER
.store:
        CALL vw_ckstore
        INCM vw_nck
        IFZ
            INCM vw_nck+1
        ENDIF
        RET

; keep every second checkpoint; the spacing doubles
; (called while vw_pos = vw_spos = the row being added)
vw_thin:
        MOVM vw_z, vw_spos
        MOVM vw_z+1, vw_spos+1
        MOVM vw_z+2, vw_spos+2
        STI vw_d, 0
        STI vw_d+1, 0
        STI vw_s, 0
        STI vw_s+1, 0
        DO
            LD2 vw_s+1, vw_nck+1    ; while s < nck
            EQU
            IFNZ
                LD2 vw_s, vw_nck
                LTU
                BREAKZ
            ELSE
                LD2 vw_s+1, vw_nck+1
                LTU
                BREAKZ
            ENDIF
            MOVM vw_i, vw_s
            MOVM vw_i+1, vw_s+1
            CALL vw_ckload
            MOVM vw_spos, vw_pos
            MOVM vw_spos+1, vw_pos+1
            MOVM vw_spos+2, vw_pos+2
            MOVM vw_i, vw_d
            MOVM vw_i+1, vw_d+1
            CALL vw_ckstore
            INCM vw_d
            IFZ
                INCM vw_d+1
            ENDIF
            INCM vw_s           ; s += 2
            IFZ
                INCM vw_s+1
            ENDIF
            INCM vw_s
            IFZ
                INCM vw_s+1
            ENDIF
        FOREVER
        MOVM vw_nck, vw_d
        MOVM vw_nck+1, vw_d+1
        INCM vw_sh
        MOVM vw_spos, vw_z
        MOVM vw_spos+1, vw_z+1
        MOVM vw_spos+2, vw_z+2
        MOVM vw_pos, vw_z
        MOVM vw_pos+1, vw_z+1
        MOVM vw_pos+2, vw_z+2
        RET

; vw_pos <- start of row vw_r.  X <- 1 if the row exists.
vw_seekrow:
        LD vw_hex
        IFNZ                    ; hex: rows < total, position 8 * r
            LD2 vw_r+1, vw_total+1
            EQU
            IFNZ
                LD2 vw_r, vw_total
                LTU
                ST vw_ch
            ELSE
                LD2 vw_r+1, vw_total+1
                LTU
                ST vw_ch
            ENDIF
            LD vw_ch            ; (r < total)
            IFZ
                RET
            ENDIF
            MOVM vw_z, vw_r
            MOVM vw_z+1, vw_r+1
            STI vw_z+2, 0
            LDX 3
            PSH
            DO                  ; vw_z <<= 3
                LD vw_z+2
                DBL
                PSH
                LD vw_z+1
                ROL
                BTS
                POPY
                BOR
                ST vw_z+2
                LD vw_z+1
                DBL
                PSH
                LD vw_z
                ROL
                BTS
                POPY
                BOR
                ST vw_z+1
                LD vw_z
                DBL
                ST vw_z
                POP
                DEC
                PSH
            WHILENZ
            POP
            MOVM vw_pos, vw_z
            MOVM vw_pos+1, vw_z+1
            MOVM vw_pos+2, vw_z+2
            LDX 1
            RET
        ENDIF
        CALL vw_behind          ; text: known that far?
        IFNZ
            CALL vw_extend
            CALL vw_behind
            IFNZ
                CLR             ; the text ends before row vw_r
                RET
            ENDIF
        ENDIF
        MOVM vw_i, vw_r         ; checkpoint r >> sh ...
        MOVM vw_i+1, vw_r+1
        MOVM vw_n, vw_sh
        DO
            LD vw_n
            BREAKZ
            LD vw_i
            SHR
            PSH
            LD vw_i+1
            BTS
            ROR
            POPY
            BOR
            ST vw_i
            LD vw_i+1
            SHR
            ST vw_i+1
            DECM vw_n
        FOREVER
        CALL vw_ckload          ; ... then r & (2^sh - 1) rows on
        STI vw_ch, 1
        MOVM vw_n, vw_sh
        DO
            LD vw_n
            BREAKZ
            LD vw_ch
            DBL
            ST vw_ch
            DECM vw_n
        FOREVER
        LD vw_ch                ; (spacing <= 128: 8-bit arithmetic)
        DEC
        PSH
        LD vw_r
        POPY
        AND
        ST vw_n
        STI vw_draw, 0
        DO
            LD vw_n
            BREAKZ
            CALL vw_row
            DECM vw_n
        FOREVER
        LDX 1
        RET

; draw rows vw_top .. +6 and the status row
vw_screen:
        MOVM vw_r, vw_top
        MOVM vw_r+1, vw_top+1
        CALL vw_seekrow
        ST vw_ex
        STI vw_draw, 1
        STI vw_sink, 0
        STI vw_t, 0             ; (row counter, 8 bit)
        DO
            VOUTI ESC
            VOUTI 'Y'
            LD vw_t
            VOUT
            VOUTI 0
            LD vw_ex
            IFNZ
                LD vw_hex
                IFNZ
                    CALL vw_hexrow
                ELSE
                    CALL vw_row
                ENDIF
                CALL vw_eof
                NOTB
                ST vw_ex
            ELSE
                VOUTI ESC
                VOUTI 'K'
            ENDIF
            INCM vw_t
            EQI VW_ROWS
        WHILEZ
        ; status: "name  a-b/total" ... "\x18\x19 q"
        VOUTI ESC
        VOUTI 'Y'
        VOUTI VW_ROWS
        VOUTI 0
        STI vw_col, 0
        STI vw_i, 0
        DO
            LD vw_i
            ADDI vw_title
            RDX
            BREAKZ
            VOUT
            INCM vw_col
            INCM vw_i
        FOREVER
        VOUTI ' '
        INCM vw_col
        MOVM vw_t, vw_top       ; first row shown (1-based)
        MOVM vw_t+1, vw_top+1
        INCM vw_t
        IFZ
            INCM vw_t+1
        ENDIF
        CALL vw_dec16
        VOUTI '-'               ; last row shown
        INCM vw_col
        LD vw_top
        ADDI VW_ROWS
        ST vw_t
        LTI VW_ROWS
        PSH
        LD vw_top+1
        POPY
        ADD
        ST vw_t+1
        LD vw_known             ; (at most the total)
        IFNZ
            LD2 vw_total+1, vw_t+1
            EQU
            IFNZ
                LD2 vw_total, vw_t
                LTU
                ST vw_ch
            ELSE
                LD2 vw_total+1, vw_t+1
                LTU
                ST vw_ch
            ENDIF
            LD vw_ch
            IFNZ
                MOVM vw_t, vw_total
                MOVM vw_t+1, vw_total+1
            ENDIF
        ENDIF
        CALL vw_dec16
        VOUTI '/'
        INCM vw_col
        LD vw_known
        IFNZ
            MOVM vw_t, vw_total
            MOVM vw_t+1, vw_total+1
            CALL vw_dec16
        ELSE
            VOUTI '?'
            INCM vw_col
        ENDIF
        LD vw_col
        LTI SCR_COLS-5
        IFNZ                    ; "(up)(down) q" at the right end
            VOUTI ESC
            VOUTI 'K'
            VOUTI ESC
            VOUTI 'Y'
            VOUTI VW_ROWS
            VOUTI SCR_COLS-5
            VOUTI $18           ; up / down arrows
            VOUTI $19
            VOUTI ' '
            VOUTI 'q'
        ELSE
            VOUTI ESC
            VOUTI 'K'
        ENDIF
        RET

; one row down, if there is a row below the screen
vw_down:
        LD vw_top
        ADDI VW_ROWS
        ST vw_r
        LTI VW_ROWS
        PSH
        LD vw_top+1
        POPY
        ADD
        ST vw_r+1
        CALL vw_seekrow
        IFNZ
            INCM vw_top
            IFZ
                INCM vw_top+1
            ENDIF
        ENDIF
        RET

vw_up:
        LD2 vw_top, vw_top+1
        BOR
        IFZ
            RET
        ENDIF
        LD vw_top
        IFZ
            DECM vw_top+1
        ENDIF
        DECM vw_top
        RET

; the content fits in 7 rows: print it through the console
vw_inline:
        STI vw_sink, 1
        LD vw_hex
        IFNZ
            STI vw_pos, 0
            STI vw_pos+1, 0
            STI vw_pos+2, 0
            DO
                CALL vw_eof
                BREAKNZ
                CALL vw_hexrow
                VOUTI LF
            FOREVER
            RET
        ENDIF
        STI vw_pos, 0           ; a file or the capture buffer: its lines,
        STI vw_pos+1, 0         ; their bytes shown as in the viewer, so
        STI vw_pos+2, 0         ; that none moves the cursor or starts an
        STI vw_ch, LF           ; escape sequence
        DO
            CALL vw_eof
            BREAKNZ
            CALL vw_get
            ST vw_ch
            LD vw_err           ; a damaged file: stop where it breaks
            BREAKNZ
            LD vw_ch
            EQI LF
            IFZ
                CALL vw_safe
            ENDIF
            LD vw_ch
            VOUT
        FOREVER
        LD vw_ch                ; end the last line
        EQI LF
        IFZ
            VOUTI LF
        ENDIF
        RET
