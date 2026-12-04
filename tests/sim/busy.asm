; Power-on leaves the display controller idle, with --random-ram as
; without. OUTs come faster than the display takes bytes, so the output
; queue fills and OUT waits; the test stops the machine at a cycle limit
; and the state shows how many instructions completed by then. A display
; left busy for 1600 cycles at the start (the simulator before this, with
; --random-ram, which powered on a second time) takes no byte in that
; time, so the queue fills sooner and fewer instructions complete.
        LDX 'a'
        .rept 300
        OUT
        .endr
        HLT
