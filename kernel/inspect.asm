; Read-only catalog of the installed operating system, with disassembly.
; Each entry is name, start address, exclusive end address.
c_os:
        CALL sh_split
        SET16 sh_tp, os_parts
        LD sh_w1
        BNZ .find
        STI sh_cap, 1
        LDX CON_BANK
        SBK
        CALL con_capon
        LDX SH_BANK
        SBK
        KPRINTLN "OS part       address range"
.list:
        LPMP sh_tp
        BZ sh_main
        STI sh_i, 0
        DO
            LPMP sh_tp
            PSH
            INC16 sh_tp
            POP
            BREAKZ
            KPUTC
            INCM sh_i
        FOREVER
        DO
            KPUTI ' '
            INCM sh_i
            EQI 14
        WHILEZ
        CALL os_range
        KNEWLINE
        J .list
.find:
        LPMP sh_tp
        IFZ
            KPRINTLN "unknown OS part"
            JP sh_main
        ENDIF
        MOVM sh_p, sh_w1
.compare:
        LPMP sh_tp
        ST sh_ch
        LDP sh_p
        PSH
        LD sh_ch
        POPY
        EQU
        BZ .skip
        LD sh_ch
        BZ .found
        INCM sh_p
        INC16 sh_tp
        J .compare
.skip:
        LPMP sh_tp
        PSH
        INC16 sh_tp
        POP
        BNZ .skip
        INC16 sh_tp
        INC16 sh_tp
        INC16 sh_tp
        INC16 sh_tp
        J .find
.found:
        INC16 sh_tp
        LPMP sh_tp
        ST K_P
        INC16 sh_tp
        LPMP sh_tp
        ST K_P+1
        INC16 sh_tp
        LPMP sh_tp
        ST sh_off
        INC16 sh_tp
        LPMP sh_tp
        ST sh_off+1
        LD2 sh_off, K_P
        LTU
        PSH
        LD2 sh_off, K_P
        SUB
        ST K_N
        LD2 sh_off+1, K_P+1
        SUB
        POPY
        SUB
        ST K_N+1
        STI K_A, $FF
        STI K_B, 12             ; flash source + disassembly
        MOVM K_T0, sh_w1
        CALL vw_start
        JP sh_main

; Print start-end; advance sh_tp past the four address bytes.
os_range:
        LPMP sh_tp
        ST sh_off
        INC16 sh_tp
        LPMP sh_tp
        ST K_A
        CALL k_puthex
        MOVM K_A, sh_off
        CALL k_puthex
        KPUTI '-'
        INC16 sh_tp
        LPMP sh_tp
        ST sh_off
        INC16 sh_tp
        LPMP sh_tp
        ST sh_off+1
        INC16 sh_tp
        DEC16 sh_off
        MOVM K_A, sh_off+1
        CALL k_puthex
        MOVM K_A, sh_off
        CALL k_puthex
        RET

os_parts:
        .asciz "core"
        .dw 0, kernel_end
        .asciz "fs"
        .dw os_fs_start, os_fs_end
        .asciz "console"
        .dw os_console_start, os_console_end
        .asciz "view"
        .dw os_view_start, os_view_end
        .asciz "shell"
        .dw os_shell_start, os_shell_end
        .asciz "edit"
        .dw os_edit_start, os_edit_end
        .asciz "hexedit"
        .dw os_hexedit_start, os_hexedit_end
        .asciz "asm"
        .dw os_asm_start, os_asm_end
        .db 0
