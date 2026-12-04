; script.asm - start the script /s with k_script and exit; the shell then
; runs its lines, one before each prompt.
        .include "kernel.inc"
        .org APP_START

PATH = $C0

main:
        BANK 0
        STI PATH, '/'
        STI PATH+1, 's'
        STI PATH+2, 0
        STI K_P, PATH
        KCALL k_script
        KPRINTLN "script /s started"
        CLR
        RET
