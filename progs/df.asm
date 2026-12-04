; df.asm - /bin/df: free space, and free entries in the file table
        .include "kernel.inc"
        .org APP_START
        KCALL f_free
        BNZ u_check
        MOVM u_n, K_B
        MOVM u_i, K_N           ; KB = sectors * 3.5 (3580 bytes each)
        STI K_N, 0
        STI K_N+1, 0
        DO                      ; K_N = 7 * sectors
            LD u_i
            BREAKZ
            LD K_N
            ADDI 7
            ST K_N
            LTI 7
            PSH
            LD K_N+1
            POPY
            ADD
            ST K_N+1
            DECM u_i
        FOREVER
        LD K_N+1                ; / 2
        BTS
        ROR
        PSH
        LD K_N
        SHR
        POPY
        BOR
        ST K_N
        LD K_N+1
        SHR
        ST K_N+1
        KCALL k_putdec16
        KPRINT "K free, "
        MOVM K_A, u_n
        KCALL k_putdec
        KPRINTLN " entries left"
        KEXIT 0
        .include "util.inc"
