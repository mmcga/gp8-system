; ============================================================================
; asm.inc - the GP8K native assembler (/bin/asm)
;
;   asm src [out]        (default out: src without its extension, or
;                         src.x if it has none)
;
; Two passes over the source file (f_gets), output written with f_putc as
; an executable: "G8", load address (LE), code.  Runs as an application
; and uses only system calls.
;
; Language (a subset of gp8asm, spec/asm.md):
;   label:  MNEMONIC operand    ; comment
;   NAME = expression
;   all 65 instructions; LDX/LDY/LDR/SYS take a byte expression
;   pseudo-instructions (fixed sizes):
;     CALL t (11)  RET (2)  JP t (5)  BZ t / BNZ t (8, far, X kept)
;     JR t / BZS t / BNZS t (3, short: -128..127)  LD a (2)
;     ST a (3)  STI a,v (5)  PUSHI v (3)  PRINT "text" (12+len)
;   directives: .org .db .dw .ascii .asciz .fill n[,v]
;   expressions: + - & | (left to right), unary -, ( ), lo( ), hi( ),
;     decimal, $hex, 0xhex, 'c', $ = current address, symbols
;   symbols are case-sensitive (max 12 characters); mnemonics are not.
;   The kernel ABI names (k_putc, f_open, K_A, E_EOF, ...) are predefined.
;
; RAM: common RAM (.cvar) for the state, bank 0 window for the line and
; file names, banks 2-33 for a 256-entry hashed symbol table of 16-byte
; entries: name[13], flags, value (LE).
; ============================================================================

AS_SYMBANK = 2
AS_OUT     = 3                  ; the output pass

AK_IMP   = 0
AK_IMM   = 1
AK_CALL  = 2
AK_RET   = 3
AK_JP    = 4
AK_BZ    = 5
AK_BNZ   = 6
AK_JR    = 7
AK_BZS   = 8
AK_BNZS  = 9
AK_ST    = 10
AK_STI   = 11
AK_PRINT = 12
AK_PUSHI = 13
AK_ORG   = 14
AK_DB    = 15
AK_DW    = 16
AK_ASCII = 17
AK_ASCIZ = 18
AK_FILL  = 19

        .cvar as_pass           ; 1 collect, 2 settle, 3 output (AS_OUT)
        .cvar as_fwd            ; pass 1: a value used an unknown symbol
        .cvar as_vctx           ; evaluating a value (= .org .fill)
        .cvar as_chg            ; settle pass: a value changed
        .cvar as_npass          ; settle passes left
        .cvar as_pc, 2          ; current address
        .cvar as_spc, 2         ; address of the current statement ($)
        .cvar as_org, 2         ; load address
        .cvar as_cnt, 2         ; bytes emitted this pass
        .cvar as_line, 2        ; line number
        .cvar as_val, 2         ; expression result
        .cvar as_l, 2           ; expression: left operand
        .cvar as_t, 2           ; instruction: saved operand
        .cvar as_tok, 13        ; identifier
        .cvar as_h              ; source handle
        .cvar as_oh             ; output handle ($FF = not open)
        .cvar as_p              ; parse pointer (into as_buf)
        .cvar as_sym            ; symbol slot
        .cvar as_ea             ; address of that slot's entry
        .cvar as_found
        .cvar as_dslot          ; symbol being defined by NAME = ...
        .cvar as_nsym
        .cvar as_i
        .cvar as_k
        .cvar as_c
        .cvar as_d
        .cvar as_kind
        .cvar as_op
        .cvar as_b              ; byte to emit
        .cvar as_jmp, 2
        .cvar as_err, 2         ; error message
        .cvar as_etok           ; 1: print as_tok after the message
        .pool asm
        .var as_buf, 48         ; source line / arguments
        .var as_src, PATH_MAX+1
        .var as_out, PATH_MAX+1
        .pool main

.macro ASERR str                ; report an error and stop
        STI as_err, lo(%%m)
        STI as_err+1, hi(%%m)
        JP as_fail
%%m:    .asciz \str
.endm

.macro ASERRT str               ; ... followed by the token
        STI as_etok, 1
        ASERR \str
.endm

.macro EMITI v                  ; emit a constant byte
        STI as_b, \v
        CALL as_emitb
.endm

.macro EMITM a                  ; emit RAM[a]
        MOVM as_b, \a
        CALL as_emitb
.endm

.macro TOKPUT                   ; as_tok[as_i] <- X  (X kept)
        PSH
        LD as_i
        ADDI as_tok
        SEL
        CPY
        SEL
        POP
        WRI
.endm

; ============================================================================
; main
; ============================================================================

as_main:
        STI as_oh, $FF
        STI as_etok, 0
        STI as_line, 0
        STI as_line+1, 0
        STI as_pass, 0
        STI K_P, as_buf
        STI K_B, 48
        KCALL k_getargs
        STI as_p, as_buf
        CALL as_skipws
        STI as_i, as_src        ; first word -> as_src
        CALL as_word
        LD as_src
        IFZ
            KPRINTLN "usage: asm src [out]"
            KEXIT 1
        ENDIF
        CALL as_skipws
        STI as_i, as_out        ; second word -> as_out
        CALL as_word
        LD as_out
        IFZ
            CALL as_outname
        ENDIF
        CALL as_syminit
        STI as_fwd, 0
        STI as_vctx, 0
        STI as_pass, 1
        CALL as_run
        LD as_fwd               ; values built on later ones: settle them
        IFNZ                    ; (A = B, B = C, C = 1 needs 3 passes)
            STI as_npass, 16
            DO
                STI as_chg, 0
                STI as_pass, 2
                CALL as_run
                LD as_chg
                BREAKZ
                DECM as_npass
                IFZ
                    STI as_line, 0
                    STI as_line+1, 0
                    ASERR "values do not settle"
                ENDIF
            FOREVER
        ENDIF
        STI as_line, 0
        STI as_line+1, 0
        STI K_P, as_out         ; the output pass writes the file
        STI K_A, 1
        KCALL f_open
        IFNZ
            ASERR "cannot create output"
        ENDIF
        MOVM as_oh, K_B
        LD as_org+1
        LTI hi(APP_START)
        IFNZ
            ASERR ".org below $6000"
        ENDIF
        STI as_pass, AS_OUT
        EMITI 'G'               ; the header (as_cnt is reset by as_run)
        EMITI '8'
        EMITM as_org
        EMITM as_org+1
        CALL as_run
        MOVM K_A, as_oh
        KCALL f_close
        STI as_oh, $FF
        MOVM K_N, as_cnt
        MOVM K_N+1, as_cnt+1
        KCALL k_putdec16
        KPRINT " bytes -> "
        STI K_P, as_out
        CALL as_putram
        KNEWLINE
        KEXIT 0

; copy the word at as_p to RAM[as_i..] (max PATH_MAX), NUL-terminate
as_word:
        STI as_k, 0
        DO
            LDP as_p
            BREAKZ
            EQI ' '
            BREAKNZ
            LD as_k
            EQI PATH_MAX
            BREAKNZ
            LDP as_p
            STP as_i
            INCM as_i
            INCM as_p
            INCM as_k
        FOREVER
        CLR
        STP as_i
        RET

; as_out <- as_src without its extension (or + ".x" if it has none)
as_outname:
        STI as_i, 0
        STI as_k, $FF           ; position of the extension's '.'
        STI as_d, 0             ; start of the last path component
        DO
            LD as_i
            ADDI as_src
            RDX
            ST as_c
            PSH
            LD as_i
            ADDI as_out
            SEL
            CPY
            SEL
            POP
            WRI
            BREAKZ
            LD as_c
            EQI '/'
            IFNZ
                STI as_k, $FF
                LD as_i
                INC
                ST as_d
            ENDIF
            LD as_c
            EQI '.'
            IFNZ
                LD2 as_i, as_d  ; (a leading '.' is part of the name)
                EQU
                IFZ
                    MOVM as_k, as_i
                ENDIF
            ENDIF
            INCM as_i
        FOREVER
        LD as_k
        EQI $FF
        IFZ
            LD as_k             ; cut the extension
            ADDI as_out
            ZAPX
            RET
        ENDIF
        LD as_i                 ; append ".x" (if it fits)
        GTI PATH_MAX-2
        IFNZ
            STI as_i, PATH_MAX-2
        ENDIF
        LD as_i
        ADDI as_out
        ST as_k
        LDX '.'
        STP as_k
        INCM as_k
        LDX 'x'
        STP as_k
        INCM as_k
        CLR
        STP as_k
        RET

; print the RAM string at K_P
as_putram:
        DO
            LDP K_P
            BREAKZ
            KPUTC
            INCM K_P
        FOREVER
        RET

; one pass over the source
as_run:
        STI as_pc, lo(APP_START)
        STI as_pc+1, hi(APP_START)
        LD as_pass
        EQI 1
        IFNZ
            STI as_org, lo(APP_START)
            STI as_org+1, hi(APP_START)
        ENDIF
        STI as_cnt, 0
        STI as_cnt+1, 0
        STI as_line, 0
        STI as_line+1, 0
        STI K_P, as_src
        STI K_A, 0
        KCALL f_open
        IFNZ
            ASERR "cannot open source"
        ENDIF
        MOVM as_h, K_B
        DO
            MOVM K_A, as_h
            STI K_P, as_buf
            STI K_B, 47
            KCALL f_gets
            LD K_B
            BREAKNZ
            INC16 as_line
            LD K_N              ; f_gets cut the line: fine if the
            IFNZ                ; cut is inside a comment
                STI as_p, as_buf
                DO
                    LDP as_p
                    IFZ
                        ASERR "line too long"
                    ENDIF
                    EQI ';'
                    BREAKNZ
                    INCM as_p
                FOREVER
            ENDIF
            CALL as_doline
        FOREVER
        MOVM K_A, as_h
        KCALL f_close
        RET

; report as_err (and as_tok), remove the output, exit 2
as_fail:
        LD as_line
        PSH
        LD as_line+1
        POPY
        BOR
        IFNZ
            KPRINT "line "
            MOVM K_N, as_line
            MOVM K_N+1, as_line+1
            KCALL k_putdec16
            KPRINT ": "
        ENDIF
        MOVM K_P, as_err
        MOVM K_P+1, as_err+1
        KCALL k_puts
        LD as_etok
        IFNZ
            STI K_P, as_tok
            CALL as_putram
        ENDIF
        KNEWLINE
        LD as_oh
        EQI $FF
        IFZ
            MOVM K_A, as_oh
            KCALL f_close
            STI K_P, as_out
            KCALL f_delete
        ENDIF
        KEXIT 2                 ; (the kernel closes the source)

; ============================================================================
; lines
; ============================================================================

as_doline:
        MOVM as_spc, as_pc
        MOVM as_spc+1, as_pc+1
        STI as_p, as_buf
        CALL as_skipws
        CALL as_eol
        IFNZ
            RET
        ENDIF
        CALL as_needid
        CALL as_ident
        LDP as_p
        EQI ':'
        IFNZ                    ; label
            INCM as_p
            CALL as_deflabel
            CALL as_skipws
            CALL as_eol
            IFNZ
                RET
            ENDIF
            CALL as_needid
            CALL as_ident
        ELSE
            CALL as_skipws
            LDP as_p
            EQI '='
            IFNZ                ; NAME = expression
                INCM as_p
                CALL as_defconst
                J as_endline
            ENDIF
        ENDIF
        CALL as_upper
        CALL as_mnem
        IFZ
            ASERRT "unknown "
        ENDIF
        LD as_kind              ; call the handler for this kind
        DBL
        ADDI lo(as_kinds)
        ST as_jmp
        LDX hi(as_kinds)
        ST as_jmp+1
        LPMP as_jmp
        PSH
        INC16 as_jmp
        LPMP as_jmp
        ST as_jmp+1
        POP
        ST as_jmp
        CALLV as_jmp
as_endline:
        CALL as_skipws
        CALL as_eol
        IFZ
            ASERR "junk at end"
        ENDIF
        RET

; error unless an identifier starts at as_p
as_needid:
        LDP as_p
        ST as_c
        CALL as_isalpha
        IFZ
            ASERR "syntax"
        ENDIF
        RET

; X <- 1 at the end of the statement (NUL or ';')
as_eol:
        LDP as_p
        IFZ
            LDX 1
            RET
        ENDIF
        EQI ';'
        RET

as_skipws:
        DO
            LDP as_p
            EQI ' '
            PSH
            LDP as_p
            EQI TAB
            POPY
            BOR
            BREAKZ
            INCM as_p
        FOREVER
        RET

; X <- 1 if as_c is a letter, '_' or '.'
as_isalpha:
        LD as_c
        ORI $20
        SUBI 'a'
        LTI 26
        IFNZ
            RET
        ENDIF
        LD as_c
        EQI '_'
        IFNZ
            RET
        ENDIF
        LD as_c
        EQI '.'
        RET

; X <- 1 if as_c can continue an identifier
as_isidc:
        CALL as_isalpha
        IFNZ
            RET
        ENDIF
        LD as_c
        SUBI '0'
        LTI 10
        RET

; read an identifier at as_p into as_tok
as_ident:
        STI as_i, 0
        DO
            LDP as_p
            ST as_c
            CALL as_isidc
            BREAKZ
            LD as_i
            EQI 12
            IFNZ
                ASERR "name too long"
            ENDIF
            LD as_c
            TOKPUT
            INCM as_i
            INCM as_p
        FOREVER
        CLR
        TOKPUT
        RET

; as_tok to upper case
as_upper:
        STI as_i, 0
        DO
            LD as_i
            ADDI as_tok
            RDX
            BREAKZ
            ST as_c
            SUBI 'a'
            LTI 26
            IFNZ
                LD as_c
                SUBI $20
                TOKPUT
            ENDIF
            INCM as_i
        FOREVER
        RET

; look as_tok up in the mnemonic table: X <- 1, as_kind, as_op
as_mnem:
        SET16 as_jmp, as_mnems
.entry:
        LPMP as_jmp
        IFZ
            RET                 ; end of the table: X = 0
        ENDIF
        STI as_i, 0
.cmp:
        LPMP as_jmp
        ST as_c
        LD as_i
        ADDI as_tok
        RDX
        PSH
        LD as_c
        POPY
        EQU
        BZ .skip
        LD as_c
        BZ .match
        INC16 as_jmp
        INCM as_i
        J .cmp
.skip:
        LPMP as_jmp
        ST as_c
        INC16 as_jmp
        LD as_c
        BNZ .skip
        INC16 as_jmp            ; kind, opcode
        INC16 as_jmp
        J .entry
.match:
        INC16 as_jmp
        LPMP as_jmp
        ST as_kind
        INC16 as_jmp
        LPMP as_jmp
        ST as_op
        LDX 1
        RET

; ============================================================================
; symbols
; ============================================================================

; select the bank of slot as_sym; as_ea <- entry address
as_sel:
        LD as_sym
        ANDI 7
        SWN
        ORI $80
        ST as_ea
        LD as_sym
        SHR
        SHR
        SHR
        ADDI AS_SYMBANK
        SBK
        RET

; clear the table, enter the predefined symbols
as_syminit:
        STI as_sym, 0
        DO
            CALL as_sel
            LD as_ea
            ZAPX
            CLR
            SBK
            INCM as_sym
        WHILENZ
        STI as_nsym, 0
        SET16 as_jmp, as_predef
        DO
            LPMP as_jmp
            BREAKZ
            STI as_i, 0         ; name -> as_tok
            DO
                LPMP as_jmp
                TOKPUT
                PSH
                INC16 as_jmp
                INCM as_i
                POP
            WHILENZ
            LPMP as_jmp         ; value
            ST as_val
            INC16 as_jmp
            LPMP as_jmp
            ST as_val+1
            INC16 as_jmp
            CALL as_find
            CALL as_insert
        FOREVER
        RET

; as_sym <- slot of as_tok (found) or the empty slot where it belongs.
; X, as_found <- 1 if found.  BANK 0 on return.
as_find:
        STI as_sym, 0           ; hash
        STI as_i, 0
        DO
            LD as_i
            ADDI as_tok
            RDX
            BREAKZ
            PSH
            LD as_sym
            ROL
            POPY
            XOR
            ST as_sym
            INCM as_i
        FOREVER
        STI as_k, 0
        DO
            CALL as_sel
            LD as_ea
            RDX
            IFZ                 ; empty: not present
                CLR
                SBK
                ST as_found
                RET
            ENDIF
            STI as_i, 0         ; compare names
            DO
                LD2 as_ea, as_i
                ADD
                RDX
                ST as_c
                LD as_i
                ADDI as_tok
                RDX
                PSH
                LD as_c
                POPY
                EQU
                BREAKZ
                LD as_c
                IFZ
                    CLR         ; match
                    SBK
                    LDX 1
                    ST as_found
                    RET
                ENDIF
                INCM as_i
            FOREVER
            CLR
            SBK
            INCM as_sym
            INCM as_k
            IFZ
                ASERR "too many symbols"
            ENDIF
        FOREVER

; enter as_tok with value as_val (defined) in the empty slot as_sym
as_insert:
        LD as_nsym
        EQI 255
        IFNZ
            ASERR "too many symbols"
        ENDIF
        INCM as_nsym
        CALL as_sel
        STI as_i, 0
        DO
            LD as_i
            ADDI as_tok
            RDX
            PSH
            LD2 as_ea, as_i
            ADD
            SEL
            CPY
            SEL
            POP
            WRI
            INCM as_i
            EQI 13
        WHILEZ
        CLR
        SBK
        CALL as_setval
        RET

; value of slot as_sym <- as_val
as_setval:
        CALL as_sel
        LD as_ea
        ADDI 14
        SEL
        CPY
        SEL
        LD as_val
        WRI
        LD as_ea
        ADDI 15
        SEL
        CPY
        SEL
        LD as_val+1
        WRI
        CLR
        SBK
        RET

; as_val <- value of slot as_sym
as_getval:
        CALL as_sel
        LD as_ea
        ADDI 14
        RDX
        ST as_val
        LD as_ea
        ADDI 15
        RDX
        ST as_val+1
        CLR
        SBK
        RET

; label as_tok = as_pc
as_deflabel:
        CALL as_find
        MOVM as_val, as_pc
        MOVM as_val+1, as_pc+1
        LD as_pass
        EQI 1
        IFNZ
            LD as_found
            IFNZ
                ASERRT "duplicate "
            ENDIF
            CALL as_insert
            RET
        ENDIF
        CALL as_getval          ; later passes: did it move?
        LD2 as_val, as_pc
        EQU
        PSH
        LD2 as_val+1, as_pc+1
        EQU
        POPY
        AND
        IFZ
            LD as_pass
            EQI AS_OUT
            IFNZ
                ASERRT "phase error "
            ENDIF
            STI as_chg, 1       ; settle pass: take the new address
            MOVM as_val, as_pc
            MOVM as_val+1, as_pc+1
            CALL as_setval
        ENDIF
        RET

; NAME (as_tok) = expression
as_defconst:
        CALL as_find
        LD as_pass
        EQI 1
        IFNZ
            LD as_found
            IFNZ
                ASERRT "duplicate "
            ENDIF
            STI as_val, 0       ; enter it now (its slot stays put)
            STI as_val+1, 0
            CALL as_insert
        ENDIF
        MOVM as_dslot, as_sym
        CALL as_getval          ; the value so far
        MOVM as_t, as_val
        MOVM as_t+1, as_val+1
        STI as_vctx, 1
        CALL as_expr
        STI as_vctx, 0
        LD as_pass
        EQI 1
        IFZ                     ; a later pass: did it change?
            LD2 as_t, as_val
            EQU
            PSH
            LD2 as_t+1, as_val+1
            EQU
            POPY
            AND
            IFZ
                LD as_pass
                EQI AS_OUT
                IFNZ
                    ASERRT "phase error "
                ENDIF
                STI as_chg, 1
            ENDIF
        ENDIF
        MOVM as_sym, as_dslot
        CALL as_setval
        RET

; ============================================================================
; expressions (16 bit)
; ============================================================================

as_expr:
        CALL as_term
        DO
            CALL as_skipws
            LDP as_p
            ST as_c
            EQI '+'
            PSH
            LD as_c
            EQI '-'
            POPY
            BOR
            PSH
            LD as_c
            EQI '&'
            POPY
            BOR
            PSH
            LD as_c
            EQI '|'
            POPY
            BOR
            BREAKZ
            INCM as_p
            LD as_val           ; left operand and operator on the stack
            PSH
            LD as_val+1
            PSH
            LD as_c
            PSH
            CALL as_term
            POP
            ST as_c
            POP
            ST as_l+1
            POP
            ST as_l
            LD as_c
            EQI '+'
            IFNZ
                LD2 as_l, as_val
                ADD
                ST as_val
                LD2 as_val, as_l
                LTU             ; carry
                PSH
                LD2 as_l+1, as_val+1
                ADD
                POPY
                ADD
                ST as_val+1
            ENDIF
            LD as_c
            EQI '-'
            IFNZ
                LD2 as_l, as_val
                LTU             ; borrow
                PSH
                LD2 as_l, as_val
                SUB
                ST as_val
                LD2 as_l+1, as_val+1
                SUB
                POPY
                SUB
                ST as_val+1
            ENDIF
            LD as_c
            EQI '&'
            IFNZ
                LD2 as_l, as_val
                AND
                ST as_val
                LD2 as_l+1, as_val+1
                AND
                ST as_val+1
            ENDIF
            LD as_c
            EQI '|'
            IFNZ
                LD2 as_l, as_val
                BOR
                ST as_val
                LD2 as_l+1, as_val+1
                BOR
                ST as_val+1
            ENDIF
        FOREVER
        RET

as_term:
        CALL as_skipws
        LDP as_p
        ST as_c
        EQI '-'
        IFNZ                    ; unary minus: ~v + 1
            INCM as_p
            CALL as_term
            LD as_val
            NOT
            ST as_val
            LD as_val+1
            NOT
            ST as_val+1
            INC16 as_val
            RET
        ENDIF
        LD as_c
        EQI '('
        IFNZ
            INCM as_p
            CALL as_expr
            CALL as_close
            RET
        ENDIF
        LD as_c
        EQI '$'
        IFNZ
            INCM as_p
            LDP as_p
            ST as_c
            CALL as_hexdig
            IFZ
                MOVM as_val, as_spc ; "$" = address of the statement
                MOVM as_val+1, as_spc+1
                RET
            ENDIF
            CALL as_hexnum
            RET
        ENDIF
        LD as_c
        EQI $27
        IFNZ                    ; 'c'
            INCM as_p
            LDP as_p
            ST as_c
            EQI '\\'
            IFNZ
                INCM as_p
                CALL as_escape
            ENDIF
            MOVM as_val, as_c
            STI as_val+1, 0
            INCM as_p
            LDP as_p
            EQI $27
            IFZ
                ASERR "bad character"
            ENDIF
            INCM as_p
            RET
        ENDIF
        LD as_c
        SUBI '0'
        LTI 10
        IFNZ                    ; number
            LD as_c
            EQI '0'
            IFNZ
                LD as_p         ; 0x...
                INC
                RDX
                ORI $20
                EQI 'x'
                IFNZ
                    INCM as_p
                    INCM as_p
                    LDP as_p
                    ST as_c
                    CALL as_hexdig
                    IFZ
                        ASERR "bad number"
                    ENDIF
                    CALL as_hexnum
                    RET
                ENDIF
            ENDIF
            STI as_val, 0       ; decimal
            STI as_val+1, 0
            DO
                LDP as_p
                SUBI '0'
                ST as_d
                LTI 10
                BREAKZ
                CALL as_mul10
                LD2 as_val, as_d
                ADD
                ST as_val
                LD2 as_val, as_d
                LTU
                PSH
                LD as_val+1
                POPY
                ADD
                ST as_val+1
                INCM as_p
            FOREVER
            RET
        ENDIF
        LD as_c
        CALL as_isalpha         ; (CALL: as_isalpha reads as_c)
        IFNZ
            CALL as_ident
            LDP as_p            ; lo( / hi( ?
            EQI '('
            IFNZ
                LD as_tok+2
                IFZ
                    LD as_tok+1
                    EQI 'o'
                    PSH
                    LD as_tok
                    EQI 'l'
                    POPY
                    AND
                    IFNZ
                        INCM as_p
                        CALL as_expr
                        CALL as_close
                        STI as_val+1, 0
                        RET
                    ENDIF
                    LD as_tok+1
                    EQI 'i'
                    PSH
                    LD as_tok
                    EQI 'h'
                    POPY
                    AND
                    IFNZ
                        INCM as_p
                        CALL as_expr
                        CALL as_close
                        MOVM as_val, as_val+1
                        STI as_val+1, 0
                        RET
                    ENDIF
                ENDIF
            ENDIF
            CALL as_find        ; a symbol
            IFNZ
                CALL as_getval
                RET
            ENDIF
            LD as_pass
            EQI AS_OUT
            IFNZ
                ASERRT "undefined "
            ENDIF
            LD as_vctx          ; not known yet: a value built on it must
            IFNZ                ; be settled in another pass
                STI as_fwd, 1
            ENDIF
            STI as_val, 0
            STI as_val+1, 0
            RET
        ENDIF
        ASERR "bad expression"

; expect ')'
as_close:
        CALL as_skipws
        LDP as_p
        EQI ')'
        IFZ
            ASERR "')' expected"
        ENDIF
        INCM as_p
        RET

; X <- 1 if as_c is a hex digit; as_d <- its value
as_hexdig:
        LD as_c
        SUBI '0'
        ST as_d
        LTI 10
        IFNZ
            RET
        ENDIF
        LD as_c
        ORI $20
        SUBI 'a'
        ST as_d
        LTI 6
        IFNZ
            LD as_d
            ADDI 10
            ST as_d
            LDX 1
            RET
        ENDIF
        CLR
        RET

; hexadecimal digits at as_p -> as_val
as_hexnum:
        STI as_val, 0
        STI as_val+1, 0
        DO
            LDP as_p
            ST as_c
            CALL as_hexdig
            BREAKZ
            CALL as_shl
            CALL as_shl
            CALL as_shl
            CALL as_shl
            LD2 as_val, as_d
            BOR
            ST as_val
            INCM as_p
        FOREVER
        RET

as_shl:                         ; as_val <<= 1
        LD as_val
        ROL
        BTS
        PSH
        LD as_val+1
        DBL
        POPY
        BOR
        ST as_val+1
        LD as_val
        DBL
        ST as_val
        RET

as_mul10:                       ; as_val *= 10
        CALL as_shl             ; 2x
        MOVM as_l, as_val
        MOVM as_l+1, as_val+1
        CALL as_shl
        CALL as_shl             ; 8x
        LD2 as_val, as_l        ; + 2x
        ADD
        ST as_val
        LD2 as_val, as_l
        LTU
        PSH
        LD2 as_val+1, as_l+1
        ADD
        POPY
        ADD
        ST as_val+1
        RET

; the escape character at as_p (after a backslash) -> as_c
as_escape:
        LDP as_p
        ST as_c
        EQI 'n'
        IFNZ
            STI as_c, LF
        ENDIF
        LD as_c
        EQI 'r'
        IFNZ
            STI as_c, CR
        ENDIF
        LD as_c
        EQI 't'
        IFNZ
            STI as_c, TAB
        ENDIF
        LD as_c
        EQI 'e'
        IFNZ
            STI as_c, ESC
        ENDIF
        LD as_c
        EQI '0'
        IFNZ
            STI as_c, 0
        ENDIF
        RET

; ============================================================================
; output
; ============================================================================

; emit as_b: written in pass 2, counted in both
as_emitb:
        LD as_pass
        EQI AS_OUT
        IFNZ
            MOVM K_A, as_oh
            MOVM K_B, as_b
            KCALL f_putc
            IFNZ
                ASERR "write failed"
            ENDIF
        ENDIF
        INC16 as_pc
        INC16 as_cnt
        RET

; pass 2: as_val must fit in a byte (-128..255)
as_chkbyte:
        LD as_pass
        EQI AS_OUT
        IFZ
            RET
        ENDIF
        LD as_val+1
        IFZ
            RET
        ENDIF
        EQI $FF
        IFNZ
            LD as_val
            LTI $80
            IFZ
                RET
            ENDIF
        ENDIF
        ASERR "value too big"

; as_val <- as_val - (as_pc + 3): a short branch offset, checked in pass 2
as_short:
        LD as_pc                ; as_l = pc + 3
        ADDI 3
        ST as_l
        LTI 3
        PSH
        LD as_pc+1
        POPY
        ADD
        ST as_l+1
        LD2 as_val, as_l        ; val - l
        LTU
        PSH
        LD2 as_val, as_l
        SUB
        ST as_val
        LD2 as_val+1, as_l+1
        SUB
        POPY
        SUB
        ST as_val+1
        LD as_pass
        EQI AS_OUT
        IFZ
            RET
        ENDIF
        LD as_val+1             ; -128..127
        IFZ
            LD as_val
            LTI $80
            IFNZ
                RET
            ENDIF
        ELSE
            LD as_val+1
            EQI $FF
            IFNZ
                LD as_val
                LTI $80
                IFZ
                    RET
                ENDIF
            ENDIF
        ENDIF
        ASERR "branch too far"

; emit JP as_val
as_emitjp:
        EMITI $2B               ; LDY lo
        EMITM as_val
        EMITI $2A               ; LDX hi
        EMITM as_val+1
        EMITI $20               ; GTO
        RET

; emit CALL as_val: LDY lo, LDX hi, CAL; to a kernel entry, SYS n
as_emitcall:
        LD as_val+1
        LTI hi(APP_START)
        IFNZ                    ; a kernel entry: the system call SYS n,
            EMITI $3D           ; n = the slot / 8, + $40 for the OS's
            LD as_val+1
            ANDI $10
            DBL
            DBL
            PSH
            LD as_val
            SHR
            SHR
            SHR
            POPY
            BOR
            ST as_t
            EMITM as_t
            RET
        ENDIF
        EMITI $2B               ; LDY lo
        EMITM as_val
        EMITI $2A               ; LDX hi
        EMITM as_val+1
        EMITI $41               ; CAL
        RET

; a string literal at as_p: emit its bytes
as_string:
        CALL as_skipws
        LDP as_p
        EQI '"'
        IFZ
            ASERR "string expected"
        ENDIF
        INCM as_p
        DO
            LDP as_p
            IFZ
                ASERR "unterminated string"
            ENDIF
            ST as_c
            EQI '"'
            BREAKNZ
            LD as_c
            EQI '\\'
            IFNZ
                INCM as_p
                CALL as_escape
            ENDIF
            EMITM as_c
            INCM as_p
        FOREVER
        INCM as_p
        RET

; skip spaces, expect ','
as_comma:
        CALL as_skipws
        LDP as_p
        EQI ','
        IFZ
            ASERR "',' expected"
        ENDIF
        INCM as_p
        RET

; ============================================================================
; instruction handlers (kind AK_*); as_op = opcode
; ============================================================================

ah_imp:
        EMITM as_op
        RET

ah_imm:
        CALL as_expr
        CALL as_chkbyte
        EMITM as_op
        EMITM as_val
        RET

ah_call:
        STI as_vctx, 1          ; its size depends on its value (SYS or CAL),
        CALL as_expr            ; so a forward reference needs the settle
        STI as_vctx, 0          ; passes
        CALL as_emitcall
        RET

ah_ret:
        EMITI $2F               ; PLL
        EMITI $30               ; PPC
        RET

ah_jp:
        CALL as_expr
        CALL as_emitjp
        RET

ah_bz:                          ; LDY 5 ; JNZ (skip the JP) ; JP t
        CALL as_expr
        EMITI $2B
        EMITI 5
        EMITI $2D
        CALL as_emitjp
        RET

ah_bnz:
        CALL as_expr
        EMITI $2B
        EMITI 5
        EMITI $2C
        CALL as_emitjp
        RET

ah_jr:                          ; LDX off ; JMP
        CALL as_expr
        CALL as_short
        EMITI $2A
        EMITM as_val
        EMITI $0D
        RET

ah_bzs:                         ; LDY off ; JZ
        CALL as_expr
        CALL as_short
        EMITI $2B
        EMITM as_val
        EMITI $2C
        RET

ah_bnzs:
        CALL as_expr
        CALL as_short
        EMITI $2B
        EMITM as_val
        EMITI $2D
        RET

ah_st:                          ; LDY a ; WRI
        CALL as_expr
        CALL as_chkbyte
        EMITI $2B
        EMITM as_val
        EMITI $25
        RET

ah_sti:                         ; LDX v ; LDY a ; WRI
        CALL as_expr
        CALL as_chkbyte
        MOVM as_t, as_val
        CALL as_comma
        CALL as_expr
        CALL as_chkbyte
        EMITI $2A
        EMITM as_val
        EMITI $2B
        EMITM as_t
        EMITI $25
        RET

ah_pushi:                       ; LDX v ; PSH
        CALL as_expr
        CALL as_chkbyte
        EMITI $2A
        EMITM as_val
        EMITI $0E
        RET

ah_print:                       ; CALL k_putsi ; .asciz "text"
        SET16 as_val, k_putsi
        CALL as_emitcall
        CALL as_string
        EMITI 0
        RET

ah_org:
        STI as_vctx, 1
        CALL as_expr
        STI as_vctx, 0
        LD2 as_cnt, as_cnt+1
        BOR
        IFZ                     ; before any code: the load address
            MOVM as_org, as_val
            MOVM as_org+1, as_val+1
            MOVM as_pc, as_val
            MOVM as_pc+1, as_val+1
            RET
        ENDIF
        DO                      ; later: pad forward with $FF
            LD2 as_pc, as_val
            EQU
            PSH
            LD2 as_pc+1, as_val+1
            EQU
            POPY
            AND
            BREAKNZ
            LD2 as_pc+1, as_val+1
            EQU
            IFZ
                LD2 as_pc+1, as_val+1
                XCH
                LTU             ; target high < pc high: backwards
                IFNZ
                    ASERR ".org backwards"
                ENDIF
            ELSE
                LD2 as_pc, as_val
                XCH
                LTU
                IFNZ
                    ASERR ".org backwards"
                ENDIF
            ENDIF
            EMITI $FF
        FOREVER
        RET

ah_db:
        DO
            CALL as_skipws
            LDP as_p
            EQI '"'
            IFNZ
                CALL as_string
            ELSE
                CALL as_expr
                CALL as_chkbyte
                EMITM as_val
            ENDIF
            CALL as_skipws
            LDP as_p
            EQI ','
            BREAKZ
            INCM as_p
        FOREVER
        RET

ah_dw:
        DO
            CALL as_expr
            EMITM as_val
            EMITM as_val+1
            CALL as_skipws
            LDP as_p
            EQI ','
            BREAKZ
            INCM as_p
        FOREVER
        RET

ah_ascii:
        CALL as_string
        RET

ah_asciz:
        CALL as_string
        EMITI 0
        RET

ah_fill:                        ; .fill count [, value]
        STI as_vctx, 1
        CALL as_expr
        STI as_vctx, 0
        MOVM as_t, as_val
        MOVM as_t+1, as_val+1
        STI as_b, 0
        CALL as_skipws
        LDP as_p
        EQI ','
        IFNZ
            INCM as_p
            CALL as_expr
            CALL as_chkbyte
        ELSE
            STI as_val, 0
        ENDIF
        DO
            LD2 as_t, as_t+1
            BOR
            BREAKZ
            EMITM as_val
            DEC16 as_t
        FOREVER
        RET

; ============================================================================
; tables
; ============================================================================

        .if lo($) > 256-40       ; (the handler index is added to the low byte)
        .align 64
        .endif
as_kinds:
        .dw ah_imp, ah_imm, ah_call, ah_ret, ah_jp, ah_bz, ah_bnz, ah_jr
        .dw ah_bzs, ah_bnzs, ah_st, ah_sti, ah_print, ah_pushi, ah_org
        .dw ah_db, ah_dw, ah_ascii, ah_asciz, ah_fill

        .include "as_tables.inc"
