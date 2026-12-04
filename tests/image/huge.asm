; huge.asm - a program as large as the application area, 0x6000-0xFFFF
; (40KiB, more than the 20KiB the area had): it prints "start", calls a
; routine in its last bytes, which calls one at its start. It prints all
; three lines only if k_exec loaded all of it.
        .include "kernel.inc"
        .org APP_START
main:
        KPRINTLN "start"
        CALL last
        CLR
        RET
first:
        KPRINTLN "first"
        RET
        .fill $10000 - (tail_end - last) - $, 0
last:
        KPRINTLN "end"
        CALL first
        RET
tail_end:
        .assert $ == $10000, "huge.asm must end at 0xFFFF"
