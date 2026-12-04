; write.asm - /bin/write: write f  (lines from the keyboard until a line ".")
        .include "kernel.inc"
        .org APP_START
        .cvar w_line, ARGS_MAX
        CALL u_init
        CALL u_need1
        CALL u_open1w
        DO
            STI K_P, w_line
            STI K_B, 47
            KCALL k_readln
            LD w_line
            EQI '.'
            PSH
            LD w_line+1
            ISZ
            POPY
            AND
            BREAKNZ
            MOVM K_A, u_h1
            STI K_P, w_line
            KCALL f_puts
            BNZ u_fail1
            MOVM K_A, u_h1
            STI K_B, LF
            KCALL f_putc
            BNZ u_fail1
        FOREVER
        KEXIT 0
        .include "util.inc"
