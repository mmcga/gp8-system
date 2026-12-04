; touch.asm - /bin/touch: touch f  (make an empty file, unless f exists)
        .include "kernel.inc"
        .org APP_START
        CALL u_init
        CALL u_need1
        MOVM K_P, u_w1
        STI K_N, u_info
        KCALL f_stat
        IFZ
            KEXIT 0             ; exists: nothing to do
        ENDIF
        CALL u_open1w           ; (closed, and so made, when the program ends)
        KEXIT 0
        .include "util.inc"
