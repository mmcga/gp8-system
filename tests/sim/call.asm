; CAL in kernel mode. With 8189 bytes on the stack it pushes the address
; after it, high byte first, and jumps to X:Y. With 8191 it faults F02,
; pushes nothing, and PC stays on the CAL.
        .org 0x0000
fill:   PSH                     ; push until full, then drop two: SP = 8189
        FUL
        LDY fill - here
        JZ
here:   POP
        POP
        LDX hi(subr)
        LDY lo(subr)
        CAL                     ; pushes 0x00, then 0x0C

        .org 0x0100
subr:   SEL
        PEK                     ; B <- 0C, the low byte on top
        SEL
        CAL                     ; F02 at 0x0103
