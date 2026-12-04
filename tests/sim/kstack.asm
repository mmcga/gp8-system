; An interrupt needs two bytes on the kernel stack. With 8190 there already,
; the tick stops the machine with F02 even while a program runs in user
; mode, and PC stays on the program.
        .include "prelude.inc"

        .org 0x0000
fill:   PSH                     ; push until full, then drop one: SP = 8190
        FUL
        BZ fill
        POP
        LDX 127
        SBK
        LDX 1
        LDY 0xAA
        WRI                     ; a tick every millisecond
        LDY 0xAB
        WRI                     ; enable
        CLR
        SBK
        LDX 0xB0
        LDY 2
        SSR
        CLR
        LDY 1
        SSR                     ; EPC = 0xB000
        LDX 1
        LDY 5
        SSR                     ; SMODE = user
        ERET

        .org 0xB000
loop:   J loop
