; Frozen quirks from the assembler's ground rules.
        .db 0x10, $10, 0b1010, 10h, 0FFh
        .db 0x10 + 1
X.equ 5
Y .set 6
Z = 7
        .db X, Y, Z
        .macro HERE x
        .db \x
        .endm
        HERE $ + 1
        .db defined(EARLY), defined(LATE)
        .ifdef EARLY
        .db 9
        .else
        .db 8
        .endif
EARLY = 1
        .ifdef EARLY
        .db 1
        .endif
        .db later - $
later:  NOP
abc = 1
ABC = 2
