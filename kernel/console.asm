; ============================================================================
; console.asm - the console: a scrolling 32x8 terminal on the LCD, and the line
; editor (k_edline / k_readln)
;
; Everything printed through the system calls (k_putc, k_puts, k_putsi,
; k_puthex, k_putdec...) arrives here byte by byte (OS_CONPUT).  The console
; keeps a copy of the screen (banks 58/59) and:
;   * scrolls the screen up when text goes below the last row (the LCD
;     itself would clear it);
;   * tracks the cursor and the escape sequences a program sends
;     (ESC Y row col, ESC K, ESC D code r0..r7, ESC C flags), so the copy
;     always matches the LCD;
;   * positions the LCD explicitly (ESC Y) instead of relying on its
;     deferred wrap / newline rules;
;   * can capture output into RAM instead (banks 2-41), which the shell
;     uses to decide between printing a command's output and opening the
;     viewer.
; Programs that draw with raw OUT bypass the copy; the shell redraws the
; screen from the copy when they end.
; ============================================================================

CAP_BANK  = 2                   ; capture buffer: banks 2..41
CAP_MAX   = 40*128              ; 5120 bytes
EL_MAX    = 47                  ; longest line k_edline edits

        .pool con               ; ---- bank CON_BANK ------------------------
        .var con_row            ; cursor
        .var con_col
        .var con_pend           ; 1: a character went into column 31
        .var con_lrow           ; where the LCD's own cursor is ($FF: unknown)
        .var con_lcol
        .var con_esc            ; escape state: 0 none, 1 ESC, 2 Y row,
        .var con_escn           ;   3 Y col, 4 D data (con_escn left), 5 C
        .var con_yrow
        .var con_curs           ; cursor flags (ESC C)
        .var con_ch             ; the byte being processed
        .var con_sbank          ; caller's bank
        .var con_ret, 2         ; caller's return address
        .var con_cap            ; 1: capturing
        .var con_cpos, 2        ; capture: bytes so far
        .var con_covf           ; capture: overflowed
        .var con_dpos, 2        ; con_dumpcap: position
        .var con_i              ; row / column scratch
        .var con_j
        .var con_k
        .var con_a              ; screen-copy cell address ...
        .var con_b              ; ... and bank
        .var con_v              ; the byte for scr_put
        .var el_buf, EL_MAX+1   ; line being edited
        .var el_len
        .var el_pos
        .var el_scroll
        .var el_row
        .var el_col0
        .var el_w
        .var el_max
        .var el_flags
        .var el_key
        .var el_i
        .pool view              ; ---- bank VIEW_BANK (shared) ---------------
        .var el_hist, EL_MAX+1  ; the last line entered
        .var el_hlen
        .pool main

.macro RAWOUT v                 ; send a constant byte to the LCD
        LDX \v
        OUT
.endm

; ---- entry from the kernel core (JP OS_CONPUT): the byte is on the stack,
; under the caller's return address
con_put:
        GBK
        PSH
        LDX CON_BANK
        SBK
        POP
        ST con_sbank
        SAVERET con_ret
        POP
        ST con_ch
        ST K_LAST
        CALL con_byte
        LD con_ret+1
        PSH
        LD con_ret
        PSH
        LD con_sbank
        SBK
        RET

; process con_ch (BANK = CON_BANK)
con_byte:
        LD con_cap
        BNZ con_capture
        LD con_esc
        BNZ con_escape
        LD con_ch
        IFZ
            RET                 ; NUL
        ENDIF
        EQI LF
        BNZ con_lf
        LD con_ch
        EQI CR
        BNZ con_cr
        LD con_ch
        EQI BS
        BNZ con_bs
        LD con_ch
        EQI TAB
        BNZ con_tab
        LD con_ch
        EQI FF
        BNZ con_ff
        LD con_ch
        EQI ESC
        IFNZ
            STI con_esc, 1
            RET
        ENDIF
        LD con_ch
        EQI BEL
        IFNZ
            LD con_ch
            OUT
            RET
        ENDIF
        ; fall into con_print

; print con_ch at the cursor and advance
con_print:
        LD con_pend
        IFNZ
            CALL con_newline
        ENDIF
        MOVM con_i, con_row
        MOVM con_j, con_col
        CALL scr_addr
        MOVM con_v, con_ch
        CALL scr_put
        CALL con_sync
        LD con_ch
        OUT
        LD con_col
        EQI SCR_COLS-1
        IFNZ
            STI con_pend, 1     ; the LCD wraps late: position it next time
            STI con_lrow, $FF
        ELSE
            INCM con_col
            INCM con_lcol
        ENDIF
        RET

; move the LCD cursor to the console cursor if it is elsewhere
con_sync:
        LD2 con_lrow, con_row
        EQU
        PSH
        LD2 con_lcol, con_col
        EQU
        POPY
        AND
        IFNZ
            RET
        ENDIF
        RAWOUT ESC
        RAWOUT 'Y'
        LD con_row
        OUT
        LD con_col
        OUT
        MOVM con_lrow, con_row
        MOVM con_lcol, con_col
        RET

; cursor to the start of the next row, scrolling at the bottom
con_newline:
        STI con_pend, 0
        STI con_col, 0
        LD con_row
        EQI SCR_ROWS-1
        IFNZ
            CALL con_scroll
        ELSE
            INCM con_row
        ENDIF
        RET

con_lf:
        CALL con_newline
        CALL con_sync
        RET

con_cr:
        STI con_col, 0
        STI con_pend, 0
        CALL con_sync
        RET

con_bs:                         ; back one position, nothing erased
        LD con_pend
        IFNZ
            STI con_pend, 0
        ELSE
            LD con_col
            IFNZ
                DECM con_col
            ENDIF
        ENDIF
        CALL con_sync
        RET

con_tab:                        ; next multiple of 4
        LD con_pend
        IFNZ
            CALL con_newline
        ENDIF
        LD con_col
        ORI 3
        INC
        ST con_col
        LTI SCR_COLS
        IFZ
            STI con_col, SCR_COLS-1
        ENDIF
        CALL con_sync
        RET

con_ff:
        CALL scr_clear
        RAWOUT FF
        STI con_row, 0
        STI con_col, 0
        STI con_pend, 0
        STI con_lrow, 0
        STI con_lcol, 0
        RET

; escape sequences: track them, pass them to the LCD
con_escape:
        LD con_esc
        EQI 1
        IFNZ
            STI con_esc, 0
            LD con_ch
            EQI 'Y'
            IFNZ
                STI con_esc, 2
                RET
            ENDIF
            LD con_ch
            EQI 'K'
            IFNZ                ; clear to the end of the row
                LD con_pend
                BNZ .ret
                CALL con_sync
                RAWOUT ESC
                RAWOUT 'K'
                MOVM con_i, con_row
                MOVM con_j, con_col
                CALL scr_clreol
.ret:
                RET
            ENDIF
            LD con_ch
            EQI 'D'
            IFNZ                ; define a glyph: 9 more bytes
                RAWOUT ESC
                RAWOUT 'D'
                STI con_escn, 9
                STI con_esc, 4
                RET
            ENDIF
            LD con_ch
            EQI 'C'
            IFNZ
                STI con_esc, 5
                RET
            ENDIF
            J con_byte          ; unknown: the ESC is dropped
        ENDIF
        LD con_esc
        EQI 2
        IFNZ
            MOVM con_yrow, con_ch
            STI con_esc, 3
            RET
        ENDIF
        LD con_esc
        EQI 3
        IFNZ
            STI con_esc, 0
            LD con_yrow
            LTI SCR_ROWS
            IFZ
                STI con_yrow, SCR_ROWS-1
            ENDIF
            MOVM con_row, con_yrow
            MOVM con_col, con_ch
            LTI SCR_COLS
            IFZ
                STI con_col, SCR_COLS-1
            ENDIF
            STI con_pend, 0
            STI con_lrow, $FF   ; always sent: the program may have moved
            CALL con_sync       ; the LCD with raw output
            RET
        ENDIF
        LD con_esc
        EQI 4
        IFNZ
            LD con_ch
            OUT
            DECM con_escn
            IFZ
                STI con_esc, 0
            ENDIF
            RET
        ENDIF
        STI con_esc, 0          ; 5: cursor flags
        MOVM con_curs, con_ch
        RAWOUT ESC
        RAWOUT 'C'
        LD con_curs
        OUT
        RET

; capture mode: append con_ch to the capture buffer
con_capture:
        LD con_cpos+1
        LTI hi(CAP_MAX)
        IFZ
            STI con_covf, 1     ; full: the rest is dropped
            RET
        ENDIF
        MOVM con_i, con_cpos
        MOVM con_k, con_cpos+1
        CALL cap_addr
        MOVM con_v, con_ch
        CALL scr_put
        INC16 con_cpos
        RET

; con_a, con_b <- address and bank of capture position con_k:con_i
cap_addr:
        LD con_i
        ORI $80
        ST con_a
        LD con_i
        ROL
        BTS
        PSH
        LD con_k
        DBL
        POPY
        BOR
        ADDI CAP_BANK
        ST con_b
        RET

; ---- the screen copy ----------------------------------------------------------

; con_a, con_b <- address and bank of cell (con_i, con_j)
scr_addr:
        LD con_i
        ANDI 3
        SWN
        DBL                     ; (row & 3) * 32
        PSH
        LD con_j
        POPY
        ADD
        ORI $80
        ST con_a
        LD con_i
        SHR
        SHR
        ADDI SCR_BANK
        ST con_b
        RET

; cell (con_a, con_b) <- con_v   (BANK back to CON_BANK).  The same pair
; addresses the capture buffer (cap_addr).
scr_put:
        LD con_v
        PSH
        LD con_a
        PSH
        LD con_b
        SBK
        POPY
        POP
        WRI
        LDX CON_BANK
        SBK
        RET

; X <- cell (con_a, con_b)
scr_get:
        LD con_a
        PSH
        LD con_b
        SBK
        POP
        RDX
        PSH
        LDX CON_BANK
        SBK
        POP
        RET

; clear row con_i from column con_j in the copy
scr_clreol:
        DO
            LD con_j
            EQI SCR_COLS
            BREAKNZ
            CALL scr_addr
            STI con_v, ' '
            CALL scr_put
            INCM con_j
        FOREVER
        RET

scr_clear:
        STI con_i, 0
        DO
            STI con_j, 0
            CALL scr_clreol
            INCM con_i
            EQI SCR_ROWS
        WHILEZ
        RET

; copy row con_k to row con_i
scr_copyrow:
        STI con_j, 0
        DO
            LD con_i
            PSH
            MOVM con_i, con_k
            CALL scr_addr
            CALL scr_get
            ST con_v
            POP
            ST con_i
            CALL scr_addr
            CALL scr_put
            INCM con_j
            EQI SCR_COLS
        WHILEZ
        RET

; scroll the screen up one row (the cursor stays on the last row)
con_scroll:
        LD con_ch
        PSH
        STI con_i, 0
        DO
            LD con_i
            INC
            ST con_k
            CALL scr_copyrow
            INCM con_i
            EQI SCR_ROWS-1
        WHILEZ
        STI con_j, 0            ; con_i = 7
        CALL scr_clreol
        CALL con_redraw
        POP
        ST con_ch
        RET

; draw the whole screen from the copy
con_redraw:
        RAWOUT ESC
        RAWOUT 'C'
        RAWOUT 0                ; hide while repainting; retain con_curs
        STI con_i, 0
        DO
            RAWOUT ESC
            RAWOUT 'Y'
            LD con_i
            OUT
            CLR
            OUT
            STI con_k, SCR_COLS     ; length without trailing spaces
            DO
                LD con_k
                BREAKZ
                DEC
                ST con_j
                CALL scr_addr
                CALL scr_get
                EQI ' '
                BREAKZ
                DECM con_k
            FOREVER
            STI con_j, 0
            DO
                LD2 con_j, con_k
                EQU
                BREAKNZ
                CALL scr_addr
                CALL scr_get
                OUT
                INCM con_j
            FOREVER
            LD con_k
            EQI SCR_COLS
            IFZ
                RAWOUT ESC
                RAWOUT 'K'
            ENDIF
            INCM con_i
            EQI SCR_ROWS
        WHILEZ
        STI con_lrow, $FF
        CALL con_sync
        RAWOUT ESC
        RAWOUT 'C'
        LD con_curs
        OUT
        RET

; ---- services for the kernel (BANK = CON_BANK) ----------------------------

con_init:
        STI con_esc, 0
        STI con_cap, 0
        STI con_curs, 0
        LDX VIEW_BANK           ; no line to recall yet
        SBK
        STI el_hlen, 0
        LDX CON_BANK
        SBK
        RAWOUT ESC              ; cursor hidden
        RAWOUT 'C'
        RAWOUT 0
        CALL con_ff
        RET

; finish the current line and move the content down so that the cursor
; is on the last row, at column 0 (the shell's prompt row)
con_bottom:
        LD con_col
        PSH
        LD con_pend
        POPY
        BOR
        IFNZ
            CALL con_newline
        ENDIF
        LD con_row
        EQI SCR_ROWS-1
        IFNZ
            RET
        ENDIF
        ; d = 7 - row: rows row-1..0 move down by d, rows 0..d-1 clear
        LDX SCR_ROWS-1
        PSH
        LD con_row
        POPY
        XCH
        SUB
        ST con_ch               ; d
        LD con_row
        ST con_k
        DO                      ; rows row-1 .. 0
            LD con_k
            BREAKZ
            DECM con_k
            LD2 con_k, con_ch
            ADD
            ST con_i
            CALL scr_copyrow
        FOREVER
        STI con_i, 0            ; clear rows 0 .. d-1 and row 7
        DO
            LD2 con_i, con_ch
            EQU
            BREAKNZ
            STI con_j, 0
            CALL scr_clreol
            INCM con_i
        FOREVER
        STI con_i, SCR_ROWS-1
        STI con_j, 0
        CALL scr_clreol
        STI con_row, SCR_ROWS-1
        STI con_col, 0
        CALL con_redraw
        RET

con_capon:
        STI con_cap, 1
        STI con_cpos, 0
        STI con_cpos+1, 0
        STI con_covf, 0
        RET

con_capoff:
        STI con_cap, 0
        RET

; print the captured bytes on the screen
con_dumpcap:
        STI con_cap, 0
        STI con_dpos, 0
        STI con_dpos+1, 0
        DO
            LD2 con_dpos, con_cpos
            EQU
            PSH
            LD2 con_dpos+1, con_cpos+1
            EQU
            POPY
            AND
            BREAKNZ
            MOVM con_i, con_dpos
            MOVM con_k, con_dpos+1
            CALL cap_addr
            CALL scr_get
            ST con_ch
            CALL con_byte
            INC16 con_dpos
        FOREVER
        RET

; ============================================================================
; Caller buffers
; ============================================================================

; X <- 0 if the caller's buffer K_T0 .. K_T0+K_T1-1 (K_T1 >= 1) is usable,
; else E_RANGE: it must not wrap around, must not reach the kernel cells
; $70-$7F (also through bank 1, which shows the common area in the
; window) and must not lie in a kernel bank's window.
u_chkbuf:
        LD2 K_T0, K_T1
        ADD
        DEC
        PSH                     ; last address
        LD K_T0
        POPY
        PSHY
        XCH
        LTU                     ; last < first: wraps around
        IFNZ
            POP
            LDX E_RANGE
            RET
        ENDIF
        LD K_T0
        LTI $80
        IFNZ                    ; common RAM: below $70
            POP
            GTI $6F
            IFNZ
                LDX E_RANGE
            ENDIF
            RET                 ; (X = 0 from GTI when fine)
        ENDIF
        LD K_SAVBANK
        EQI 1
        IFNZ                    ; bank 1 = the common area again
            POP
            GTI $EF
            IFNZ
                LDX E_RANGE
            ENDIF
            RET
        ENDIF
        POP
        LD K_SAVBANK
        LTI APP_BANKS
        PSH
        LD K_SAVBANK            ; extended RAM: 128-254 (255 is the OS's)
        XORI $80
        LTI OSX_BANK-$80
        POPY
        BOR
        IFNZ
            CLR                 ; an application bank
            RET
        ENDIF
        LD K_SAVBANK
        EQI SH_BANK
        IFNZ
            CLR                 ; the shell's own buffers
            RET
        ENDIF
        LDX E_RANGE
        RET

; ============================================================================
; k_edline: edit a line on the current screen row
; ============================================================================

.macro ELBUF                    ; X <- el_buf[el_i]
        LD el_i
        ADDI el_buf
        RDX
.endm

sys_edline:
        GBK
        ST K_SAVBANK
        LDX CON_BANK
        SBK
        MOVM el_flags, K_A
        MOVM el_max, K_B
        LTI EL_MAX+1
        IFZ
            STI el_max, EL_MAX
        ENDIF
        MOVM K_T0, K_P          ; room for max characters + NUL?
        LD el_max
        INC
        ST K_T1
        CALL u_chkbuf
        IFNZ
            STI K_B, 0          ; bad buffer: nothing read
            STI K_A, 0
            J el_leave2
        ENDIF
        STI el_len, 0
        LD el_flags
        ANDI 2
        IFNZ                    ; start with the caller's text
            DO
                LD2 el_len, el_max
                EQU
                BREAKNZ
                LD2 K_P, el_len
                ADD
                PSH
                LD K_SAVBANK
                SBK
                POP
                RDX
                PSH
                LDX CON_BANK
                SBK
                POP
                BREAKZ
                PSH
                LD el_len
                ADDI el_buf
                SEL
                CPY
                SEL
                POP
                WRI
                INCM el_len
            FOREVER
        ENDIF
        MOVM el_pos, el_len
        STI el_scroll, 0
        LD con_pend             ; the field: the rest of this row (at least
        IFNZ                    ; 8 columns, else the next row)
            CALL con_newline
        ENDIF
        LD con_col
        GTI SCR_COLS-8
        IFNZ
            CALL con_newline
        ENDIF
        MOVM el_row, con_row
        MOVM el_col0, con_col
        LDX SCR_COLS
        PSH
        LD el_col0
        POPY
        XCH
        SUB
        ST el_w
        STI con_ch, 3           ; show the cursor (blinking)
        CALL el_cursor
        DO
            CALL el_draw
            INP
            ST el_key
            EQI CR
            BREAKNZ
            LD el_key
            EQI LF
            BREAKNZ
            LD el_key
            EQI ESC
            IFNZ
                LD el_flags
                ANDI 1
                BREAKNZ         ; a field: ESC cancels
                STI el_len, 0   ; a line: ESC clears it
                STI el_pos, 0
                J .next
            ENDIF
            LD el_key
            EQI BS
            IFNZ
                LD el_pos
                BZ .next
                DECM el_pos
                CALL el_delete
                J .next
            ENDIF
            LD el_key
            EQI KEY_DEL
            IFNZ
                LD2 el_pos, el_len
                EQU
                BNZ .next
                CALL el_delete
                J .next
            ENDIF
            LD el_key
            EQI KEY_LEFT
            IFNZ
                LD el_pos
                IFNZ
                    DECM el_pos
                ENDIF
                J .next
            ENDIF
            LD el_key
            EQI KEY_RIGHT
            IFNZ
                LD2 el_pos, el_len
                LTU
                IFNZ
                    INCM el_pos
                ENDIF
                J .next
            ENDIF
            LD el_key
            EQI KEY_HOME
            IFNZ
                STI el_pos, 0
                J .next
            ENDIF
            LD el_key
            EQI KEY_END
            IFNZ
                MOVM el_pos, el_len
                J .next
            ENDIF
            LD el_key
            EQI KEY_UP
            IFNZ
                CALL el_recall
                J .next
            ENDIF
            LD el_key
            EQI KEY_DOWN
            IFNZ
                STI el_len, 0
                STI el_pos, 0
                J .next
            ENDIF
            LD el_key           ; other control codes: ignored
            LTI $20
            BNZ .next
            LD2 el_len, el_max  ; insert
            EQU
            BNZ .next
            MOVM el_i, el_len
            DO                  ; buf[i] <- buf[i-1] for i = len .. pos+1
                LD2 el_i, el_pos
                EQU
                BREAKNZ
                DECM el_i
                ELBUF
                PSH
                LD el_i
                INC
                ADDI el_buf
                SEL
                CPY
                SEL
                POP
                WRI
            FOREVER
            LD el_pos
            ADDI el_buf
            SEL
            CPY
            SEL
            LD el_key
            WRI
            INCM el_len
            INCM el_pos
.next:
        FOREVER
        STI con_ch, 0           ; hide the cursor
        CALL el_cursor
        LD el_key
        EQI ESC
        IFZ
            STI el_pos, 0       ; show the start of the line
            CALL el_draw
            LD el_len
            IFNZ                ; remember it for KEY_UP
                CALL el_store
            ENDIF
        ENDIF
        LD el_len               ; terminate and copy to the caller
        ADDI el_buf
        ZAPX
        STI el_i, 0
        DO
            ELBUF
            PSH
            LD2 K_P, el_i
            ADD
            PSH
            LD K_SAVBANK
            SBK
            POPY
            POP
            WRI
            PSH
            LDX CON_BANK
            SBK
            POP
            BREAKZ
            INCM el_i
        FOREVER
        LD el_flags
        ANDI 1
        IFZ                     ; a line: continue on the next row
            CALL con_newline
            CALL con_sync
            STI K_LAST, LF
        ENDIF
        MOVM K_B, el_key
        LD el_len
el_leave:
        ST K_A
el_leave2:
        LD K_SAVBANK
        SBK
        LD K_A
        RET

; delete el_buf[el_pos]
el_delete:
        MOVM el_i, el_pos
        DO
            LD el_i
            INC
            PSH
            LD el_len
            POPY
            EQU
            BREAKNZ
            INCM el_i           ; buf[i-1] <- buf[i]
            ELBUF
            PSH
            LD el_i
            DEC
            ADDI el_buf
            SEL
            CPY
            SEL
            POP
            WRI
        FOREVER
        DECM el_len
        RET

; ESC C con_ch
el_cursor:
        MOVM con_curs, con_ch
        RAWOUT ESC
        RAWOUT 'C'
        LD con_curs
        OUT
        RET

; show the field and place the cursor
el_draw:
        RAWOUT ESC
        RAWOUT 'C'
        RAWOUT 0                ; preserve the requested state in con_curs
        LD2 el_pos, el_scroll   ; keep the cursor inside the field
        LTU
        IFNZ
            MOVM el_scroll, el_pos
        ENDIF
        LD2 el_pos, el_scroll   ; pos - scroll >= w ?
        SUB
        PSH
        LD el_w
        POPY
        XCH
        LTU
        IFZ
            LD2 el_pos, el_w    ; scroll = pos - w + 1
            SUB
            INC
            ST el_scroll
        ENDIF
        MOVM con_row, el_row
        MOVM con_col, el_col0
        STI con_pend, 0
        STI el_i, 0
        DO
            LD2 el_i, el_w
            EQU
            BREAKNZ
            LD2 el_scroll, el_i
            ADD
            PSH
            LD el_len
            POPY
            XCH
            LTU                 ; index < len ?
            IFNZ
                LD2 el_scroll, el_i
                ADD
                ADDI el_buf
                RDX
                ST con_ch
            ELSE
                STI con_ch, ' '
            ENDIF
            STI con_pend, 0
            CALL con_print
            INCM el_i
        FOREVER
        MOVM con_row, el_row    ; the cursor
        LD2 el_pos, el_scroll
        SUB
        PSH
        LD el_col0
        POPY
        ADD
        ST con_col
        STI con_pend, 0
        CALL con_sync
        RAWOUT ESC
        RAWOUT 'C'
        LD con_curs
        OUT
        RET

; el_hist <- el_buf (bank VIEW_BANK)
el_store:
        MOVM K_T1, el_len
        STI el_i, 0
        DO
            LD2 el_i, el_len
            EQU
            BREAKNZ
            ELBUF
            PSH
            LD el_i
            ADDI el_hist
            PSH
            LDX VIEW_BANK
            SBK
            POPY
            POP
            WRI
            LDX CON_BANK
            SBK
            INCM el_i
        FOREVER
        LDX VIEW_BANK
        SBK
        MOVM el_hlen, K_T1
        LDX CON_BANK
        SBK
        RET

; el_buf <- el_hist
el_recall:
        LDX VIEW_BANK
        SBK
        MOVM K_T1, el_hlen
        LDX CON_BANK
        SBK
        LD K_T1                 ; (never longer than this field allows)
        PSH
        LD el_max
        POPY
        XCH
        LTU
        IFZ
            MOVM K_T1, el_max
        ENDIF
        STI el_i, 0
        DO
            LD2 el_i, K_T1
            EQU
            BREAKNZ
            LD el_i
            ADDI el_hist
            PSH
            LDX VIEW_BANK
            SBK
            POP
            RDX
            PSH
            LDX CON_BANK
            SBK
            LD el_i
            ADDI el_buf
            SEL
            CPY
            SEL
            POP
            WRI
            INCM el_i
        FOREVER
        MOVM el_len, K_T1
        MOVM el_pos, K_T1
        RET
