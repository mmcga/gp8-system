; An application's tick hook runs with SEL 0, as spec/kernel.md §3.5 says
; (issue #5).
;
; The test types "mon" and "r". The program installs a hook with
; k_sethook that records which accumulator is X, waits for a tick, removes
; the hook and prints what it recorded: 00 for SEL 0.

        .include "kernel.inc"
        .org 0
        .incbin "bin/kernel.bin"

SEEN = $C0                      ; in bank 0, which the hook runs with

        .org APP_START
        BANK 0
        STI SEEN, $EE           ; nothing recorded yet
        STI K_P, lo(hook)
        STI K_P+1, hi(hook)
        SEL                     ; (the program runs with SEL 1)
        KCALL k_sethook
wait:   LD SEEN
        EQI $EE
        BNZ wait
        STI K_P, 0
        STI K_P+1, 0
        KCALL k_sethook
        SEL
        LD SEEN
        ST K_A
        KCALL k_puthex          ; expect 00
        KEXIT 0

hook:   CLR                     ; X <- 0
        LDY 1                   ; Y <- 1
        LDA                     ; X <- A: 0 if A is X (SEL 0), 1 if not
        ST SEEN
        RET
