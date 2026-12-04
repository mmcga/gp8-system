; fgets.asm - read /dst with f_gets until it reports an error, printing
; the length and K_B of every call. E_EOF (01) comes only from a call that
; read nothing (spec/kernel.md §3.3; issue #9), so the last line of a file
; shows as its length and 00, followed by 00 01.
        .include "kernel.inc"
        .org APP_START

PATH = $C0                      ; "/dst"
BUF  = $C8                      ; the line, up to 40 characters
FH   = $F8                      ; the handle
ST_B = $F9                      ; K_B of the last call

main:
        BANK 0
        STI PATH, '/'
        STI PATH+1, 'd'
        STI PATH+2, 's'
        STI PATH+3, 't'
        STI PATH+4, 0
        STI K_P, PATH
        STI K_A, 0              ; read
        KCALL f_open
        IFNZ
            KPRINTLN "no /dst"
            CLR
            RET
        ENDIF
        MOVM FH, K_B
        DO
            MOVM K_A, FH
            STI K_P, BUF
            STI K_B, 40
            KCALL f_gets
            MOVM ST_B, K_B
            LD K_A              ; the length
            KPUTHEX
            KPUTI ' '
            LD ST_B
            KPUTHEX             ; K_B
            KNEWLINE
            LD ST_B
        WHILEZ
        MOVM K_A, FH
        KCALL f_close
        CLR
        RET
