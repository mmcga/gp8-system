; After a HEX load error, the rest of the record line must not run as monitor
; commands (issue #3). No program: the image is the kernel alone.
;
; The test types "mon" and "l", then a record whose length, 0x30, is over the
; limit, followed on the same line by "D1000". Commands are case-insensitive,
; so the rest of a record can spell a command (D and E are hex digits: dump
; and erase), and "D1000" alone on a line dumps flash. Then it types "i".
;
; Bytes arrive one at a time, as an upload does. The loader must discard the
; rest of the bad line, so no dump is printed, and then run "i" normally.

        .include "kernel.inc"
        .org 0
        .incbin "bin/kernel.bin"
