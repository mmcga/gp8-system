; native_call.s - assembled by the GP-8's own assembler: its CALL to a
; kernel entry is a system call (SYS n), PRINT is SYS 7 with the string,
; and a forward CALL to the program's own routine settles to CAL.
        .org $6000
start:  PRINT "native"
        LDX $21
        ST K_A
        CALL k_putc
        CALL sub
        LDX 0
        RET
sub:    PRINT " sub"
        RET
