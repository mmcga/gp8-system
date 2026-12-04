; An application's tick hook runs with SEL 0, as spec/kernel.md §3.5 says
; (issue #5).
;
; The test types "mon" and "r". The program installs a hook that records
; which accumulator is X, waits for a tick, removes the hook and prints
; what it recorded: 00 for SEL 0.

        .include "kernel.inc"
        .org 0
        .incbin "bin/kernel.bin"

SEEN = $C0                      ; in bank 0, which the hook runs with

        .org APP_START
        BANK 0
        STI SEEN, $EE           ; nothing recorded yet
        BANK OSX_BANK
        STI K_HOOK, lo(hook)    ; low byte first, then the high byte
        STI K_HOOK+1, hi(hook)
        BANK 0
wait:   LD SEEN
        EQI $EE
        BNZ wait
        BANK OSX_BANK
        STI K_HOOK+1, 0         ; no hook
        BANK 0
        LD SEEN
        ST K_A
        CALL k_puthex           ; expect 00
        HLT

hook:   CLR                     ; X <- 0
        LDY 1                   ; Y <- 1
        LDA                     ; X <- A: 0 if A is X (SEL 0), 1 if not
        ST SEEN
        RET
