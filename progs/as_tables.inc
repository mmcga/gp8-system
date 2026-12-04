; as_tables.inc - the native assembler's tables, generated from the opcode
; table (sim/opcodes.h); keep them consistent with it (docs/kernel.md)
; mnemonic table: name (upper case), kind, opcode
as_mnems:
        .asciz "NOP"
        .db AK_IMP, $00
        .asciz "HLT"
        .db AK_IMP, $01
        .asciz "SEL"
        .db AK_IMP, $02
        .asciz "LDA"
        .db AK_IMP, $03
        .asciz "CLR"
        .db AK_IMP, $04
        .asciz "INC"
        .db AK_IMP, $05
        .asciz "DEC"
        .db AK_IMP, $06
        .asciz "DBL"
        .db AK_IMP, $07
        .asciz "SHR"
        .db AK_IMP, $08
        .asciz "NOT"
        .db AK_IMP, $09
        .asciz "BTS"
        .db AK_IMP, $0A
        .asciz "SKZ"
        .db AK_IMP, $0B
        .asciz "SKN"
        .db AK_IMP, $0C
        .asciz "JMP"
        .db AK_IMP, $0D
        .asciz "PSH"
        .db AK_IMP, $0E
        .asciz "POP"
        .db AK_IMP, $0F
        .asciz "PEK"
        .db AK_IMP, $10
        .asciz "EMP"
        .db AK_IMP, $11
        .asciz "SEM"
        .db AK_IMP, $12
        .asciz "FUL"
        .db AK_IMP, $13
        .asciz "INP"
        .db AK_IMP, $14
        .asciz "OUT"
        .db AK_IMP, $15
        .asciz "ADD"
        .db AK_IMP, $16
        .asciz "SUB"
        .db AK_IMP, $17
        .asciz "IEM"
        .db AK_IMP, $18
        .asciz "OFU"
        .db AK_IMP, $19
        .asciz "AND"
        .db AK_IMP, $1A
        .asciz "BOR"
        .db AK_IMP, $1B
        .asciz "XOR"
        .db AK_IMP, $1C
        .asciz "CPY"
        .db AK_IMP, $1D
        .asciz "XCH"
        .db AK_IMP, $1E
        .asciz "SWN"
        .db AK_IMP, $1F
        .asciz "GTO"
        .db AK_IMP, $20
        .asciz "LTU"
        .db AK_IMP, $21
        .asciz "LPM"
        .db AK_IMP, $22
        .asciz "EQU"
        .db AK_IMP, $23
        .asciz "REA"
        .db AK_IMP, $24
        .asciz "WRI"
        .db AK_IMP, $25
        .asciz "PCL"
        .db AK_IMP, $26
        .asciz "PCH"
        .db AK_IMP, $27
        .asciz "ROL"
        .db AK_IMP, $28
        .asciz "ROR"
        .db AK_IMP, $29
        .asciz "LDX"
        .db AK_IMM, $2A
        .asciz "LDY"
        .db AK_IMM, $2B
        .asciz "JZ"
        .db AK_IMP, $2C
        .asciz "JNZ"
        .db AK_IMP, $2D
        .asciz "SPL"
        .db AK_IMP, $2E
        .asciz "PLL"
        .db AK_IMP, $2F
        .asciz "PPC"
        .db AK_IMP, $30
        .asciz "CLI"
        .db AK_IMP, $31
        .asciz "CLO"
        .db AK_IMP, $32
        .asciz "SBK"
        .db AK_IMP, $33
        .asciz "GBK"
        .db AK_IMP, $34
        .asciz "SPH"
        .db AK_IMP, $35
        .asciz "LDR"
        .db AK_IMM, $36
        .asciz "RDX"
        .db AK_IMP, $37
        .asciz "SPM"
        .db AK_IMP, $38
        .asciz "SPG"
        .db AK_IMP, $39
        .asciz "SER"
        .db AK_IMP, $3A
        .asciz "SCM"
        .db AK_IMP, $3B
        .asciz "RTI"
        .db AK_IMP, $3C
        .asciz "SYS"
        .db AK_IMM, $3D
        .asciz "RTE"
        .db AK_IMP, $3E
        .asciz "GSR"
        .db AK_IMP, $3F
        .asciz "SSR"
        .db AK_IMP, $40
        .asciz "CAL"
        .db AK_IMP, $41
        .asciz "LD"
        .db AK_IMM, $36
        .asciz "CALL"
        .db AK_CALL, $00
        .asciz "RET"
        .db AK_RET, $00
        .asciz "JP"
        .db AK_JP, $00
        .asciz "J"
        .db AK_JP, $00
        .asciz "BZ"
        .db AK_BZ, $00
        .asciz "BNZ"
        .db AK_BNZ, $00
        .asciz "JR"
        .db AK_JR, $00
        .asciz "BZS"
        .db AK_BZS, $00
        .asciz "BNZS"
        .db AK_BNZS, $00
        .asciz "ST"
        .db AK_ST, $00
        .asciz "STI"
        .db AK_STI, $00
        .asciz "PRINT"
        .db AK_PRINT, $00
        .asciz "PUSHI"
        .db AK_PUSHI, $00
        .asciz ".ORG"
        .db AK_ORG, $00
        .asciz ".DB"
        .db AK_DB, $00
        .asciz ".BYTE"
        .db AK_DB, $00
        .asciz ".DW"
        .db AK_DW, $00
        .asciz ".WORD"
        .db AK_DW, $00
        .asciz ".ASCII"
        .db AK_ASCII, $00
        .asciz ".ASCIZ"
        .db AK_ASCIZ, $00
        .asciz ".FILL"
        .db AK_FILL, $00
        .db 0
; predefined symbols: name, value
as_predef:
        .asciz "K_VERSION"
        .dw K_VERSION
        .asciz "SCR_BANK"
        .dw SCR_BANK
        .asciz "APP_START"
        .dw APP_START
        .asciz "RAW_PAGE"
        .dw RAW_PAGE
        .asciz "K_A"
        .dw K_A
        .asciz "K_B"
        .dw K_B
        .asciz "K_P"
        .dw K_P
        .asciz "K_N"
        .dw K_N
        .asciz "K_EXITCODE"
        .dw K_EXITCODE
        .asciz "K_LAST"
        .dw K_LAST
        .asciz "k_exit"
        .dw k_exit
        .asciz "k_putc"
        .dw k_putc
        .asciz "k_getc"
        .dw k_getc
        .asciz "k_kbhit"
        .dw k_kbhit
        .asciz "k_puts"
        .dw k_puts
        .asciz "k_putsi"
        .dw k_putsi
        .asciz "k_puthex"
        .dw k_puthex
        .asciz "k_putdec"
        .dw k_putdec
        .asciz "k_putdec16"
        .dw k_putdec16
        .asciz "k_readln"
        .dw k_readln
        .asciz "k_fread"
        .dw k_fread
        .asciz "k_fwrite"
        .dw k_fwrite
        .asciz "k_ferase"
        .dw k_ferase
        .asciz "k_version"
        .dw k_version
        .asciz "f_open"
        .dw f_open
        .asciz "f_close"
        .dw f_close
        .asciz "f_getc"
        .dw f_getc
        .asciz "f_putc"
        .dw f_putc
        .asciz "f_gets"
        .dw f_gets
        .asciz "f_delete"
        .dw f_delete
        .asciz "f_rename"
        .dw f_rename
        .asciz "f_mkdir"
        .dw f_mkdir
        .asciz "f_readdir"
        .dw f_readdir
        .asciz "f_stat"
        .dw f_stat
        .asciz "f_chdir"
        .dw f_chdir
        .asciz "f_getcwd"
        .dw f_getcwd
        .asciz "f_free"
        .dw f_free
        .asciz "k_getargs"
        .dw k_getargs
        .asciz "k_exec"
        .dw k_exec
        .asciz "f_puts"
        .dw f_puts
        .asciz "f_seek"
        .dw f_seek
        .asciz "k_edline"
        .dw k_edline
        .asciz "k_script"
        .dw k_script
        .asciz "k_uptime"
        .dw k_uptime
        .asciz "f_read"
        .dw f_read
        .asciz "f_write"
        .dw f_write
        .asciz "k_sethook"
        .dw k_sethook
        .asciz "FI_NAME"
        .dw FI_NAME
        .asciz "FI_SIZE"
        .dw FI_SIZE
        .asciz "FI_TYPE"
        .dw FI_TYPE
        .asciz "FI_LEN"
        .dw FI_LEN
        .asciz "T_FILE"
        .dw T_FILE
        .asciz "T_DIR"
        .dw T_DIR
        .asciz "NAME_MAX"
        .dw NAME_MAX
        .asciz "PATH_MAX"
        .dw PATH_MAX
        .asciz "E_OK"
        .dw E_OK
        .asciz "E_EOF"
        .dw E_EOF
        .asciz "E_NOENT"
        .dw E_NOENT
        .asciz "E_EXIST"
        .dw E_EXIST
        .asciz "E_NOTDIR"
        .dw E_NOTDIR
        .asciz "E_ISDIR"
        .dw E_ISDIR
        .asciz "E_NOTEMPTY"
        .dw E_NOTEMPTY
        .asciz "E_NOSPC"
        .dw E_NOSPC
        .asciz "E_NAME"
        .dw E_NAME
        .asciz "E_BADF"
        .dw E_BADF
        .asciz "E_BUSY"
        .dw E_BUSY
        .asciz "E_INVAL"
        .dw E_INVAL
        .asciz "E_MFILE"
        .dw E_MFILE
        .asciz "E_NOFS"
        .dw E_NOFS
        .asciz "E_NOEXEC"
        .dw E_NOEXEC
        .asciz "E_RANGE"
        .dw E_RANGE
        .asciz "E_IO"
        .dw E_IO
        .asciz "KEY_UP"
        .dw KEY_UP
        .asciz "KEY_DOWN"
        .dw KEY_DOWN
        .asciz "KEY_LEFT"
        .dw KEY_LEFT
        .asciz "KEY_RIGHT"
        .dw KEY_RIGHT
        .asciz "KEY_PGUP"
        .dw KEY_PGUP
        .asciz "KEY_PGDN"
        .dw KEY_PGDN
        .asciz "KEY_HOME"
        .dw KEY_HOME
        .asciz "KEY_END"
        .dw KEY_END
        .asciz "KEY_DEL"
        .dw KEY_DEL
        .asciz "SCR_ROWS"
        .dw SCR_ROWS
        .asciz "SCR_COLS"
        .dw SCR_COLS
        .asciz "LF"
        .dw LF
        .asciz "CR"
        .dw CR
        .asciz "FF"
        .dw FF
        .asciz "BS"
        .dw BS
        .asciz "TAB"
        .dw TAB
        .asciz "ESC"
        .dw ESC
        .asciz "BEL"
        .dw BEL
        .db 0
