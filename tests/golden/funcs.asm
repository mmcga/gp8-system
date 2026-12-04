; Function blocks: liveness, aliases and .keep.
start:  JR used_alias
        .keep kept
        .func used, used_alias
used:   NOP
used_alias:
        HLT
        .endf
        .func gone
gone:   NOP
        .endf
        .func kept
kept:   NOP
        .endf
