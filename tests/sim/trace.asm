; Three iterations through JNZ, for --trace.
        LDY -2
        LDX 3
loop:   DEC
        JNZ
        HLT
