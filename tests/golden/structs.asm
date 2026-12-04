; Structured control flow, built from the prelude's branches.
start:
        IFZ
        NOP
        ELSE
        HLT
        ENDIF
        IFNZ
        .db 1
        ENDIF
        DO
        BREAKZ
        NOP
        WHILEZ
end:    HLT
