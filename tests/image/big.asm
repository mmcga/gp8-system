; big.asm - a program longer than one sector (3580 bytes): it prints
; "start", jumps over 4000 bytes into its second sector, and prints
; "complete". Loaded whole, it prints both; the tests damage its sector
; chain, and k_exec must then refuse it instead of running part of it.
        .include "kernel.inc"
        .org APP_START
main:
        KPRINTLN "start"
        JP part2
        .fill 4000, 0
part2:
        KPRINTLN "complete"
        CLR
        RET
