; asm.asm - /bin/asm: the entry for the program built from
; asm.inc (the native assembler).
        .include "kernel.inc"
        .org APP_START
        JP as_main
        .include "asm.inc"
