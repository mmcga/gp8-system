; hexedit file: binary-safe gap buffer, hexadecimal / ASCII overwrite modes.
; Shared buffer and file primitives live in edit.asm. No flash writes until save.
hx_loop:
        CALL ed_len
        CALL hx_show
        INP
        ST ed_ch
        EQI ESC
        BNZ hx_menu
        STI ed_qarm, 0
        LD ed_ch
        EQI TAB
        IFNZ
            LD hx_mode
            XORI 1
            ST hx_mode
            J hx_cancel
        ENDIF
        LD ed_ch
        EQI KEY_LEFT
        IFNZ
            CALL ed_left
            J hx_cancel
        ENDIF
        LD ed_ch
        EQI KEY_RIGHT
        IFNZ
            CALL ed_right
            J hx_cancel
        ENDIF
        LD ed_ch
        EQI KEY_HOME
        IFNZ
            STI ed_t, 0
            STI ed_t+1, 0
            CALL ed_moveto
            J hx_cancel
        ENDIF
        LD ed_ch
        EQI KEY_END
        IFNZ
            MOV16 ed_t, ed_n
            CALL ed_moveto
            J hx_cancel
        ENDIF
        LD ed_ch
        EQI KEY_UP
        PSH
        LD ed_ch
        EQI KEY_PGUP
        POPY
        BOR
        IFNZ
            STI ed_vk, 8
            LD ed_ch
            EQI KEY_PGUP
            IFNZ
                STI ed_vk, 56
            ENDIF
            DO
                CALL ed_left
                DECM ed_vk
            WHILENZ
            J hx_cancel
        ENDIF
        LD ed_ch
        EQI KEY_DOWN
        PSH
        LD ed_ch
        EQI KEY_PGDN
        POPY
        BOR
        IFNZ
            STI ed_vk, 8
            LD ed_ch
            EQI KEY_PGDN
            IFNZ
                STI ed_vk, 56
            ENDIF
            DO
                CALL ed_right
                DECM ed_vk
            WHILENZ
            J hx_cancel
        ENDIF
        LD ed_ch
        EQI BS
        IFNZ
            CALL ed_backspace
            J hx_cancel
        ENDIF
        LD ed_ch
        EQI KEY_DEL
        IFNZ
            CALL ed_delete
            J hx_cancel
        ENDIF
        LD hx_mode
        IFNZ
            LD ed_ch
            EQI CR
            IFNZ
                STI ed_ch, LF
                J hx_write
            ENDIF
            LD ed_ch
            LTI $20
            BNZ hx_loop
            LD ed_ch
            GTI $7E
            BNZ hx_loop
            J hx_write
        ENDIF
        LD ed_ch
        CALL hx_value
        EQI $FF
        BNZ hx_loop
        LD hx_half
        IFZ
            MOVM hx_nibble, ed_ch
            STI hx_half, 1
            J hx_loop
        ENDIF
        LD2 hx_nibble, ed_ch
        SWN
        BOR
        ST ed_ch
hx_write:
        CALL ed_delete         ; overwrite; at EOF ed_delete is a no-op
        CALL ed_insert         ; EOF appends one byte
hx_cancel:
        STI hx_half, 0
        JP hx_loop

; Parse one hex digit into ed_ch. X = digit or $FF.
hx_value:
        LD ed_ch
        ORI $20
        ST ed_ch
        SUBI '0'
        LTI 10
        IFNZ
            LD ed_ch
            SUBI '0'
            ST ed_ch
            RET
        ENDIF
        LD ed_ch
        SUBI 'a'
        LTI 6
        IFNZ
            LD ed_ch
            SUBI 'a'-10
            ST ed_ch
            RET
        ENDIF
        LDX $FF
        RET

hx_menu:
        ROUT ESC
        ROUT 'C'
        ROUT 0
        STI hx_half, 0
        EDMSG "s save x save+quit q quit"
        CALL ed_status
        INP
        ST ed_vk
        EQI 's'
        PSH
        LD ed_vk
        EQI 'x'
        POPY
        BOR
        IFNZ
            CALL hx_save
            IFNZ
                LD ed_vk
                EQI 'x'
                IFNZ
                    KEXIT 0
                ENDIF
            ENDIF
            JP hx_loop
        ENDIF
        LD ed_vk
        EQI 'q'
        IFNZ
            LD ed_mod
            IFZ
                KEXIT 0
            ENDIF
            LD ed_qarm
            IFNZ
                KEXIT 0
            ENDIF
            STI ed_qarm, 1
            EDMSG "unsaved: Esc q again discards"
        ENDIF
        JP hx_loop

hx_show:
        ; Keep the selected byte on one of the seven eight-byte rows.
        MOV16 ed_top, ed_gs
        LD ed_top
        ANDI $C0              ; pages of 64: draw eight-byte rows, seven visible
        ST ed_top
        LD ed_gs
        ANDI $3F
        GTI 55
        IFNZ
            LD ed_top
            ADDI 8
            ST ed_top
        ENDIF
        ROUT ESC
        ROUT 'C'
        ROUT 0
        MOV16 ed_i, ed_top
        STI ed_row, 0
        DO
            ROUT ESC
            ROUT 'Y'
            LD ed_row
            OUT
            ROUT 0
            LD ed_i+1
            ST ed_pr
            CALL hx_byte
            LD ed_i
            ST ed_pr
            CALL hx_byte
            ROUT ' '
            MOV16 ed_s, ed_i
            STI ed_col, 0
            DO
                LT16 ed_i, ed_n
                IFNZ
                    CALL ed_get
                    ST ed_pr
                    CALL hx_byte
                ELSE
                    ROUT ' '
                    ROUT ' '
                ENDIF
                INC16 ed_i
                INCM ed_col
                EQI 8
            WHILEZ
            ROUT ' '
            MOV16 ed_i, ed_s
            STI ed_col, 0
            DO
                LT16 ed_i, ed_n
                IFNZ
                    CALL ed_get
                    ST ed_ch
                    LTI $20
                    PSH
                    LD ed_ch
                    GTI $7E
                    POPY
                    BOR
                    IFNZ
                        STI ed_ch, '.'
                    ENDIF
                    LD ed_ch
                    OUT
                ELSE
                    ROUT ' '
                ENDIF
                INC16 ed_i
                INCM ed_col
                EQI 8
            WHILEZ
            ROUT ESC
            ROUT 'K'
            INCM ed_row
            EQI 7
        WHILEZ
        LD2 ed_msg, ed_msg+1
        BOR
        IFNZ
            CALL ed_status
        ELSE
            ROUT ESC
            ROUT 'Y'
            ROUT 7
            ROUT 0
            LD hx_mode
            IFNZ
                ROUT 'A'
            ELSE
                ROUT 'H'
            ENDIF
            ROUT ' '
            LD ed_gs+1
            ST ed_pr
            CALL hx_byte
            LD ed_gs
            ST ed_pr
            CALL hx_byte
            ROUT '/'
            LD ed_n+1
            ST ed_pr
            CALL hx_byte
            LD ed_n
            ST ed_pr
            CALL hx_byte
            LD ed_mod
            IFNZ
                ROUT '*'
            ELSE
                ROUT ' '
            ENDIF
            ROUT ' '
            ROUT 'T'
            ROUT 'a'
            ROUT 'b'
            ROUT ' '
            ROUT 'm'
            ROUT 'o'
            ROUT 'd'
            ROUT 'e'
            ROUT ' '
            ROUT 'E'
            ROUT 's'
            ROUT 'c'
            ROUT ' '
            ROUT 'm'
            ROUT 'e'
            ROUT 'n'
            ROUT 'u'
            ROUT ESC
            ROUT 'K'
        ENDIF
        LD2 ed_gs, ed_top
        SUB
        ST ed_col
        SHR
        SHR
        SHR
        ST ed_row
        LD ed_col
        ANDI 7
        ST ed_col
        LD hx_mode
        IFNZ
            LD ed_col
            ADDI 22
            ST ed_col
        ELSE
            LD ed_col
            DBL
            ADDI 5
            PSH
            LD hx_half
            POPY
            ADD
            ST ed_col
        ENDIF
        ROUT ESC
        ROUT 'Y'
        LD ed_row
        OUT
        LD ed_col
        OUT
        ROUT ESC
        ROUT 'C'
        ROUT 3
        RET

hx_byte:
        LD ed_pr
        PSH
        SWN
        ST ed_ch
        CALL hx_digit
        POP
        ST ed_ch
hx_digit:
        LD ed_ch
        ANDI 15
        PSH
        GTI 9
        IFNZ
            POP
            ADDI 'A'-10
            OUT
        ELSE
            POP
            ADDI '0'
            OUT
        ENDIF
        RET

; Stage a complete binary file before replacing its name. A failed write
; leaves the original intact. Interrupted replacement leaves the staging file.
hx_save:
        SET16 ed_t, hx_temp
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
        CALL f_stat
        EQI E_NOENT
        IFZ
            EDMSG "check /.hexedit.tmp first"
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
            CALL f_delete
            STI ed_mod, 1
            CLR
            RET
        ENDIF
        STI K_P, ed_name
        CALL f_delete
        IFNZ
            EQI E_NOENT
            BZ .recover
        ENDIF
        STI K_P, ed_in
        STI K_N, ed_name
        CALL f_rename
        BNZ .recover
        STI ed_mod, 0
        EDMSG "saved"
        LDX 1
        RET
.recover:
        STI ed_mod, 1
        EDMSG "recover /.hexedit.tmp"
        CLR
        RET
hx_temp:
        .asciz "/.hexedit.tmp"
