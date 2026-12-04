; hook.asm - a tick hook set with k_sethook: it counts the ticks and prints
; a star on each (a hook may make system calls: it only ever interrupts the
; program); the program waits for three, removes the hook and says so
        .include "kernel.inc"
        .org APP_START
CNT = $C0
main:   BANK 0
        STI CNT, 0
        STI K_P, lo(hook)
        STI K_P+1, hi(hook)
        KCALL k_sethook
.wait:  LD CNT
        LTI 3
        BNZ .wait
        STI K_P, 0
        STI K_P+1, 0
        KCALL k_sethook
        KNEWLINE
        KPRINTLN "the hook ran 3 times"
        CLR
        RET

hook:   INCM CNT
        KPUTI '*'
        RET
