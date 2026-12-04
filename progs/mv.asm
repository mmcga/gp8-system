; mv.asm - /bin/mv: mv a b  (rename or move a file or directory)
        .include "kernel.inc"
        .org APP_START
        CALL u_init
        CALL u_need2
        MOVM K_P, u_w1
        MOVM K_N, u_w2
        KCALL f_rename
        J u_check
        .include "util.inc"
