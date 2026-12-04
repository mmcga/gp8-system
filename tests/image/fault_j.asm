; fault_j.asm - calls into the kernel's code: F08 at the target
        .include "kernel.inc"
        .org APP_START
        CALL k_putc             ; (KCALL k_putc is the way)
        RET
