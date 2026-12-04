; hexedit.asm - /bin/hexedit: the entry for the program built from
; edit.inc and hexedit.inc (the text and hex editors).
        .include "kernel.inc"
        .org APP_START
        JP hx_main
        .include "edit.inc"
        .include "hexedit.inc"
