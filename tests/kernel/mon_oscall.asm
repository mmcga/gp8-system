; A program started from the monitor can make the core's calls but not the
; OS's: the OS is not running (the monitor took over from it), so its
; state is not the program's to use. f_getc ends the program as a bad
; system call, exit code F0. (spec/kernel.md 3.1)
;
; The test types "mon" and "r". The program prints "core", then calls
; f_getc, and never prints "not reached".

        .include "kernel.inc"
        .org 0
        .incbin "bin/kernel.bin"

        .org APP_START
        KPRINTLN "core"
        STI K_A, 0
        KCALL f_getc
        KPRINTLN "not reached"
        KEXIT 0
