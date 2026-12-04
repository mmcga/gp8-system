; The monitor's o and r when there is nothing to start: the test types
; "mon", erases the sector that holds the OS signature ("e 1000"), then "o"
; (no OS) and "r" (no program at 0xB000). Both report "not installed".

        .include "kernel.inc"
        .org 0
        .incbin "bin/kernel.bin"
