; A HEX data record that runs past the end of its 64KiB page continues at
; the start of the next page, as Intel HEX defines it, instead of wrapping to
; the start of the same page.
;
; The test loads, in the monitor, a type 04 record selecting page 1, then 16
; bytes "ABCDEFGHIJKLMNOP" at 0xFFF8 (the last 8 cross into page 2), then
; the end record. It dumps page 1 at 0x0000, which must still be erased
; (FF), and page 2 at 0x0000, which must hold "IJKLMNOP" (49-50).

        .include "kernel.inc"
        .org 0
        .incbin "bin/kernel.bin"
