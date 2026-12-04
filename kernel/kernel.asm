; ============================================================================
; kernel.asm - GP8K 2.1, the resident kernel for the GP-8 (top-level file)
;
;   make kernel                  (bin/gp8asm kernel/kernel.asm)
;
; Flash layout of the build:
;   $0000-$0FFF  the CORE, in the write-protected loader sector (this file):
;                reset vector, system-call table $0010 + 8*n, boot (cold /
;                warm, RESET recovery), console services and line editor,
;                raw data-flash calls (page 7), and the MONITOR with an
;                Intel HEX loader that can (re)install everything else
;   $1000-$5FFF  the SYSTEM AREA (included at the end): "GPOS" signature,
;                OS call table $1010 + 8*n, file system (fs.asm,
;                fscalls.asm), console, shell and viewer
;   $6000-$FFFF  the application area (k_exec loads programs into its code RAM)
;
; Execution model: one application at a time.  A tick interrupt every
; TICK_MS keeps the uptime (and runs an application's hook); it saves and
; restores everything it touches.  Each kernel
; part has its own RAM bank (core 63, file system 62/60, shell 61); every
; system call saves the caller's BANK, switches, and restores it on return;
; PAGE is 0 outside system calls.  Applications start with BANK 0, PAGE 0,
; SEL 0, an empty stack plus a return address into the kernel, so a
; top-level RET ends the program with exit code X.
;
; The interface is specified in spec/kernel.md; docs/kernel.md describes
; the sources.
; ============================================================================

GP8K_KERNEL = 1                 ; kernel.inc: KCALL is a CALL to the slot
        .include "kernel.inc"
        .include "media.inc"     ; (bank 127: the video and audio registers)

MAGIC0  = $A5
MAGIC1  = $5A
LINEMAX = 47                    ; longest line the editor accepts

; ---- kernel private RAM (window $80-$FF, valid while BANK = K_BANK) -------
        .var k_line, LINEMAX+1  ; line buffer; also the HEX record buffer
        .var k_sp, 2            ; string pointer (puts / putsi)
        .var k_h                ; byte for puthex
        .var k_n, 2             ; number for putdec16
        .var k_p, 2             ; place value for putdec16
        .var k_d                ; current decimal digit
        .var k_any              ; a non-zero digit has been printed
        .var k_len              ; readln: characters in the line
        .var k_max              ; readln: maximum characters
        .var k_ch               ; readln / parser: current character
        .var k_pos              ; parser: RAM address in k_line
        .var k_arg, 3           ; parser: 20-bit hex argument (page:addr)
        .var k_nd               ; parser: number of hex digits read
        .var k_dv               ; parser: digit value
        .var k_cmd              ; shell: command letter
        .var k_i                ; loop counter
        .var k_erased, 16       ; loader: one bit per 4 KiB flash sector
        .var k_lpage            ; loader: current page (type 04 records)
        .var k_sum              ; loader: record checksum
        .var k_rlen             ; loader: record length
        .var k_radr, 2          ; loader: record address
        .var k_rtype            ; loader: record type
        .var k_cnt, 2           ; loader: bytes programmed
        .var k_ptr              ; loader: pointer into the record data
        .var k_sec              ; loader: sector number page*16 + addr>>12
        .var k_boots            ; resets since power-on (RAM survives RESET)
k_con = K_CON                   ; 1: the OS runs (console output, OS calls)
        .var k_oret, 2          ; i_cout: return address
        .var k_reason           ; boot: 0 cold, 1 warm, 2 program stopped
        .var k_fault            ; 0: the last program ended itself; else
                                ; its fault: $F0 + n for Fn, $F0 a bad SYS
        .var k_fpc, 2           ; ... EPC then
        .var k_fadr, 2          ; ... FADDR then (n for a bad SYS n)
        .pool osx               ; ---- bank OSX_BANK: the shell's script --
        .var sc_on              ; 1 while a script runs (sc_next)
        .var sc_line, 2         ; lines run so far (16 bits)
        .var sc_path, PATH_MAX+1 ; its path
        .rorg K_TICKS           ; the tick's cells (fixed: kernel.inc)
        .var tk_ticks
        .var tk_secs, 4
        .var tk_hook, 2
        .var tk_busy            ; 1 while the hook runs
        .rorg $C0
        .var tk_a               ; the program's A, B and BANK while its
        .var tk_b               ; hook runs
        .var tk_bank
        .var tk_pcl             ; (the PC's low byte, briefly)
        .rorg 0
        .assert tk_ticks == K_TICKS && tk_hook == K_HOOK, "tick cells moved"
        .pool main

; ---- private macros --------------------------------------------------------

.macro ENTER                    ; system call prologue: switch to kernel bank
        GBK                     ; (and PAGE 0: strings are read with LPM)
        ST K_SAVBANK
        LDX K_BANK
        SBK
        CLR
        SPG
.endm

.macro LEAVE                    ; epilogue: restore bank, X <- K_A, return
        LD K_SAVBANK
        SBK
        LD K_A
        RET
.endm

.macro MSG str                  ; print an inline string (kernel context)
        CALL i_putsi
        .asciz \str
.endm

.macro MSGLN str
        CALL i_putsi
        .ascii \str
        .db LF, 0
.endm

.macro COUT                     ; output X through the console (or raw)
        PSH
        CALL i_cout
.endm

.macro NORMSEL                  ; force SEL = 0 (A/B clobbered)
        CLR                     ; X <- 0
        LDY 1                   ; Y <- 1
        LDA                     ; X <- A: 0 if SEL=0 (A is X), 1 if SEL=1
        SKZ
        SEL
.endm

; ============================================================================
; Reset vector and system-call table
; ============================================================================
        .org $0000
        JP boot
        .org IRQ_VECTOR         ; the tick interrupt (A selected)
        PSH                     ; A and B first: the jump needs them
        SEL
        PSH                     ; B (SEL = 1 from here)
        JP irq
        .assert $ <= k_exit, "interrupt vector overflow"

        .org k_exit
        JP sys_exit
        .org k_putc
        JP sys_putc
        .org k_getc
        CLR                     ; PAGE 0, as every call returns with
        SPG
        INP
        ST K_A
        RET
        .org k_kbhit
        JP sys_kbhit
        .org k_puts
        JP sys_puts
        .org k_putsi
        JP sys_putsi
        .org k_puthex
        JP sys_puthex
        .org k_putdec
        JP sys_putdec
        .org k_putdec16
        JP sys_putdec16
        .org k_readln
        JP sys_readln
        .org k_fread
        JP sys_fread
        .org k_fwrite
        JP sys_fwrite
        .org k_ferase
        JP sys_ferase
        .org k_version
        JP sys_version
        .assert $ <= $80, "system-call table overflow"

; ============================================================================
; The kernel entry (isa.md 12.3): SYS n, and every fault in user mode.
; Programs run in user mode with the kernel stack empty; the entry runs on
; the kernel stack with the program's BANK, SEL and PAGE.  K_T0 and K_T1
; are the kernel's, so the entry may use them.
; ============================================================================
        .org $0080
u_entry:
        PSH                     ; the program's X: its exit code at the gate
        LDY 0
        GSR                     ; X = CAUSE
        ST K_T0
        LTI $80
        BNZ u_fault
        ; ---- SYS n: the call whose slot is n*8 (n = 2-15, the core's), or
        ; $1000 + (n-$40)*8 (n = $42-$57, the OS's, while the OS runs);
        ; n = 1 is k_sethook, which has no slot
        POP
        LD K_T0
        ANDI $7F
        ST K_T0
        EQI 1
        BNZ u_sethook
        LD K_T0
        LTI 16
        IFZ
            LD k_con
            BZ u_badcall
            LD K_T0
            SUBI $42
            LTI F_NSYSCALLS
            BZ u_badcall
        ENDIF
        LD K_T0                 ; (0 and 1 are not core calls)
        LTI 2
        BNZ u_badcall
        LDX hi(u_rte)           ; the handler returns to the RTE
        PSH
        LDX lo(u_rte)
        PSH
        LD K_T0
        DBL
        DBL
        DBL                     ; the slot's low byte
        PSH
        LD K_T0
        ANDI $40
        SHR
        SHR                     ; its high byte: $10 for the OS's calls
        POPY
        GTO
u_rte:  RTE

; k_sethook (SYS 1): run the routine at K_P on every tick that interrupts
; the program; K_P = 0: none.  X = K_A = 0.
u_sethook:
        GBK
        PSH
        LDX OSX_BANK
        SBK
        STI K_HOOK+1, 0
        MOVM K_HOOK, K_P
        MOVM K_HOOK+1, K_P+1
        POP
        SBK
        CLR
        SPG
        ST K_A
        RTE

u_badcall:                      ; K_T0 = n: FADDR <- n, and end as fault 0
        LD K_T0
        LDY 3
        SSR
        CLR
        LDY 4
        SSR
        ST K_T0
        J u_end

u_fault:                        ; K_T0 = CAUSE, 1-9; the program's X pushed
        LD K_T0
        EQI 8                   ; a fetch outside the application area:
        IFNZ                    ; at one of the gates?
            LDY 2
            GSR
            IFZ
                LDY 1
                GSR
                IFZ             ; $0000: the program's top-level RET
                    POP         ; its X is the exit code
                    ST K_A
                    J sys_exit
                ENDIF
                EQI 8
                IFNZ            ; $0008: its hook's RET
                    LDX OSX_BANK
                    SBK
                    LD tk_busy
                    IFNZ
                        POP
                        JP irq_hookret
                    ENDIF
                ENDIF
            ENDIF
        ENDIF
u_end:                          ; K_T0 = 0 or CAUSE: end the program
        LDX K_BANK
        SBK
        LDY 1
        GSR
        ST k_fpc
        LDY 2
        GSR
        ST k_fpc+1
        LDY 3
        GSR
        ST k_fadr
        LDY 4
        GSR
        ST k_fadr+1
        LD K_T0
        ORI $F0                 ; exit code $F0 + n for fault Fn
        ST K_A
        ST k_fault
        J sys_exit

; ============================================================================
; Boot
; ============================================================================
boot:
        LDX K_BANK
        SBK
        CLR
        SPG
        EMP
        STI k_con, 0            ; raw output until the OS takes over
        LD K_MAGIC              ; RAM survives RESET but not power-on
        EQI MAGIC0
        PSH
        LD K_MAGIC+1
        EQI MAGIC1
        POPY
        AND
        IFZ                     ; ---- cold boot
            STI K_MAGIC, MAGIC0
            STI K_MAGIC+1, MAGIC1
            STI K_RUN, 0
            STI K_EXITCODE, 0
            STI k_boots, 0
            STI k_reason, 0
            CLI
            LDX OSX_BANK        ; power-on runs the script /autoexec
            SBK
            STI K_TICKS, 0      ; (and the uptime starts)
            STI K_SECS, 0
            STI K_SECS+1, 0
            STI K_SECS+2, 0
            STI K_SECS+3, 0
            STI K_T0, sc_path-1
            SET16 K_P, k_auto-1
            DO
                INCM K_P
                INCM K_T0
                LPMP K_P
                STP K_T0
            WHILENZ
            CALL i_script
        ELSE                    ; ---- warm boot (RESET)
            LDX OSX_BANK        ; RESET stops a script
            SBK
            STI sc_on, 0
            LDX K_BANK
            SBK
            INCM k_boots
            STI k_reason, 1
            LD K_RUN
            IFNZ
                STI K_RUN, 0
                STI K_EXITCODE, $FF
                STI k_reason, 2
            ENDIF
            IEM                 ; recovery: ESC typed before RESET skips
            IFZ                 ; the operating system
                INP
                EQI ESC
                BNZ mon_boot
            ENDIF
        ENDIF
        CALL i_unhook           ; the tick: CPU RESET stopped it
        CALL i_hasos
        BZ mon_boot
os_enter:                       ; start (or restart) the operating system
        STI k_con, 1
        MOVM K_A, k_reason
        JP OS_BOOT

mon_enter:                      ; from the OS shell (mon)
        LDX K_BANK
        SBK
        CLR
        SPG
        EMP
        STI k_reason, 3
mon_boot:                       ; the monitor, with raw LCD output
        STI k_con, 0
        CLR                     ; forget the program k_exec loaded: the
        PSH                     ; loader may rewrite the code RAM
        LDY lo(OS_LOADED+1)
        LDX hi(OS_LOADED)
        SCM
        PUTI FF
        LD k_reason
        EQI 2
        IFNZ
            MSGLN "*app stopped: RESET"
        ENDIF
        LD k_reason
        EQI 1
        IFNZ
            MSGLN "*kernel restarted"
        ENDIF
        MSGLN "GP8K 2.1 monitor  h = help"
        JP shell

; start the script sc_path from its first line (BANK = OSX_BANK); the
; kernel bank is selected afterwards
i_script:
        STI sc_line, 0
        STI sc_line+1, 0
        STI sc_on, 1
        LDX K_BANK
        SBK
        RET

k_auto: .asciz "/autoexec"
        .assert hi(k_auto) == hi(k_auto+9), "k_auto crosses a page"

; X <- 1 if the operating system area is installed ("GPOS" at $1000)
i_hasos:
        LPMI OS_MAGIC
        EQI 'G'
        IFZ
            RET
        ENDIF
        LPMI OS_MAGIC+1
        EQI 'P'
        IFZ
            RET
        ENDIF
        LPMI OS_MAGIC+2
        EQI 'O'
        IFZ
            RET
        ENDIF
        LPMI OS_MAGIC+3
        EQI 'S'
        RET

; ============================================================================
; Console primitives (kernel context: BANK = K_BANK, PAGE = 0)
; ============================================================================

; output the byte on the stack (under the return address): through the
; OS console while the OS runs, else straight to the LCD
i_cout:
        LD k_con
        BZ .raw
        JP OS_CONPUT            ; returns to our caller
.raw:
        SAVERET k_oret
        POP
        OUT
        ST K_LAST
        RETFROM k_oret

; print the NUL-terminated page-0 string at k_sp; k_sp ends past the NUL
i_puts:
        DO
            LD2 k_sp+1, k_sp    ; X = high, Y = low
            LPM
            PSH
            INC16 k_sp
            POP
            BREAKZ
            COUT
        FOREVER
        RET

; print the string that follows the CALL, return behind it
i_putsi:
        SAVERET k_sp
        CALL i_puts
        RETFROM k_sp

; print k_h as two hex digits
i_puthex:
        LD k_h
        SWN
        ANDI $0F
        LOOKUP16 k_hexdigits
        COUT
        LD k_h
        ANDI $0F
        LOOKUP16 k_hexdigits
        COUT
        RET

; print k_n (16 bits, destroyed) as unsigned decimal
i_putdec16:
        STI k_any, 0
        SET16 k_p, 10000
        CALL i_decdig
        SET16 k_p, 1000
        CALL i_decdig
        SET16 k_p, 100
        CALL i_decdig
        SET16 k_p, 10
        CALL i_decdig
        LD k_n
        ADDI '0'
        COUT
        RET

; one decimal digit of k_n for place value k_p, leading zeros suppressed
i_decdig:
        STI k_d, '0'
        DO
            LD2 k_n+1, k_p+1    ; n < p ?  (high bytes first)
            LTU
            BREAKNZ
            LD2 k_n+1, k_p+1
            EQU
            IFNZ
                LD2 k_n, k_p
                LTU
                BREAKNZ
            ENDIF
            LD2 k_n, k_p        ; n -= p
            LTU                 ; borrow from the low byte
            PSH
            LD2 k_n, k_p
            SUB
            ST k_n
            LD2 k_n+1, k_p+1
            SUB
            POPY
            SUB
            ST k_n+1
            INCM k_d
        FOREVER
        LD k_d
        EQI '0'
        IFZ
            STI k_any, 1
        ENDIF
        LD k_any
        IFNZ
            LD k_d
            COUT
        ENDIF
        RET

; line editor: read up to k_max characters into k_line, echo them,
; BS/DEL erase, CR or LF ends the line (an LF is echoed).
; -> k_len = length; k_line NUL-terminated
i_readln:
        STI k_len, 0
        DO
            INP
            ST k_ch
            EQI CR
            BREAKNZ
            LD k_ch
            EQI LF
            BREAKNZ
            LD k_ch
            EQI BS
            PSH
            LD k_ch
            EQI $7F
            POPY
            BOR
            IFNZ                        ; backspace
                LD k_len
                IFNZ
                    DECM k_len
                    PUTI BS
                    PUTI ' '
                    PUTI BS
                ENDIF
            ELSE
                LD k_ch                 ; ignore control bytes, $7F and up,
                LTI $20                 ; and anything past k_max
                PSH
                LD k_ch
                GTI $7E
                POPY
                BOR
                PSH
                LD2 k_len, k_max
                EQU
                POPY
                BOR
                IFZ
                    LD k_len
                    ADDI k_line         ; X = address
                    PSH
                    LD k_ch
                    POPY
                    WRI                 ; RAM[address] <- char
                    OUT                 ; echo
                    INCM k_len
                ENDIF
            ENDIF
        FOREVER
        PUTI LF
        LD k_len
        ADDI k_line
        ZAPX                            ; terminating NUL
        RET

; X <- value of hex digit k_ch, or $FF
i_hexval:
        LD k_ch
        SUBI '0'
        PSH
        LTI 10
        IFNZ
            POP
            RET
        ENDIF
        POP
        LD k_ch
        ORI $20                         ; lower case
        SUBI 'a'
        PSH
        LTI 6
        IFNZ
            POP
            ADDI 10
            RET
        ENDIF
        POP
        LDX $FF
        RET

; parse a hex number at k_pos (leading spaces skipped) into k_arg (20 bits:
; k_arg+2 = page; unchanged if there are no digits).  X, k_nd <- digits.
i_parsehex:
        STI k_nd, 0
        DO
            LD k_pos
            RDX
            EQI ' '
            BREAKZ
            INCM k_pos
        FOREVER
        DO
            LD k_pos
            RDX
            ST k_ch
            CALL i_hexval
            ST k_dv
            EQI $FF
            BREAKNZ
            LD k_nd             ; first digit: start from 0 (without digits
            IFZ                 ; k_arg keeps its value, so "d" continues)
                STI k_arg, 0
                STI k_arg+1, 0
                STI k_arg+2, 0
            ENDIF
            ; k_arg <<= 4 (24-bit), then OR in the digit
            LD k_arg+2
            SWN
            ANDI $F0
            PSH
            LD k_arg+1
            SWN
            ANDI $0F
            POPY
            BOR
            ST k_arg+2
            LD k_arg+1
            SWN
            ANDI $F0
            PSH
            LD k_arg
            SWN
            ANDI $0F
            POPY
            BOR
            ST k_arg+1
            LD k_arg
            SWN
            ANDI $F0
            PSH
            LD k_dv
            POPY
            BOR
            ST k_arg
            INCM k_pos
            INCM k_nd
        FOREVER
        LD k_nd
        RET

; ============================================================================
; System calls
; ============================================================================

sys_exit:                       ; from k_exit (code in K_A) or a top-level RET
        CALL i_unhook
        LDX K_BANK
        SBK
        EMP
        CLR
        SPG
        NORMSEL
        STI K_RUN, 0
        MOVM K_EXITCODE, K_A
        LD k_con
        IFNZ                    ; the OS finishes the line and reports
            JP OS_RETURN        ; the exit code (it knows the cursor)
        ENDIF
        LD K_LAST               ; (monitor) finish the app's last line
        EQI LF
        IFZ
            MSG "\n"
        ENDIF
        LD K_EXITCODE
        IFNZ
            MSG "exit "
            MOVM k_h, K_EXITCODE
            CALL i_puthex
            MSG "\n"
        ENDIF
        JP shell                ; started from the monitor

; no application tick hook; the tick runs every TICK_MS, interrupts
; enabled (a program may have changed them).  BANK kept.
i_unhook:
        GBK
        PSH
        LDX OSX_BANK
        SBK
        STI K_HOOK+1, 0
        STI tk_busy, 0
        LDX MEDIA_BANK
        SBK
        STI TICK_PERIOD, TICK_MS
        STI IRQ_CONTROL, IRQ_ENABLE
        POP
        SBK
        RET

; ============================================================================
; The tick interrupt.  Entry pushed the PC, selected A and PAGE 0 and masked
; interrupts; RTI restores SEL and PAGE and unmasks.  A, B and BANK are
; saved here; RAM outside bank OSX_BANK is not touched.  The program's hook
; runs only when the tick interrupted the program itself, never the kernel:
; then no system call is under way, and EPC and SMODE are free.  It runs in
; user mode with BANK 0, SEL 0 and PAGE 0, on the program's stack with the
; gate $0008 pushed; its RET faults there and u_entry comes back to
; irq_hookret.
; ============================================================================
irq:    GBK                     ; (A and B are saved at the vector)
        PSH                     ; BANK
        LDX OSX_BANK
        SBK
        INCM K_TICKS
        EQI 100
        IFNZ                    ; a whole second
            STI K_TICKS, 0
            INCM K_SECS
            IFZ
                INCM K_SECS+1
                IFZ
                    INCM K_SECS+2
                    IFZ
                        INCM K_SECS+3
                    ENDIF
                ENDIF
            ENDIF
        ENDIF
        LD K_HOOK+1
        IFNZ                    ; the program's hook
            POP                 ; BANK, B and A wait in RAM
            ST tk_bank
            POP
            ST tk_b
            POP
            ST tk_a
            POP                 ; the interrupted PC: in the program?
            ST tk_pcl
            PEK                 ; (its high byte)
            LTI hi(APP_START)
            ST tk_busy          ; (for a moment: 1 = no, the kernel)
            LD tk_pcl
            PSH                 ; the PC back on the stack
            LD tk_busy
            BNZ irq_hookret
            LDY 7
            GSR
            LTI $1F             ; room on the program's stack for the gate?
            BZ irq_hookret
            STI tk_busy, 1
            CLR
            LDY 8
            SSR                 ; push the gate $0008, high byte first
            LDX 8
            SSR
            LD K_HOOK
            LDY 1
            SSR                 ; EPC = the hook
            LD K_HOOK+1
            LDY 2
            SSR
            LDX 1
            LDY 5
            SSR                 ; SMODE = user
            CLR
            SBK
            SEL                 ; SEL 0 (the vector left B selected)
            RTE
irq_hookret:                    ; (from u_entry: the hook has returned)
            LDX OSX_BANK
            SBK
            STI tk_busy, 0
irq_regs:   NORMSEL             ; A, B and BANK from RAM
            SEL
            LD tk_b
            SEL
            LD tk_a
            PSH
            LD tk_bank
            SBK
            POP
            RTI
        ENDIF
        POP                     ; BANK
        SBK
        POP                     ; B
        SEL
        POP                     ; A
        RTI

; start the program at K_T1:K_T0 in user mode (the monitor's r, k_exec):
; the kernel stack empty, the user stack holding only the exit gate $0000,
; BANK 0, PAGE 0, SEL 0, A = high and B = low byte of the start
u_start:
        EMP
        LDX K_BANK
        SBK
        STI k_fault, 0
        CLR
        LDY 6
        SSR
        LDY 7
        SSR                     ; USP = 0
        LDY 8
        SSR
        SSR                     ; the gate: a top-level RET ends the program
        LD K_T0
        LDY 1
        SSR
        LD K_T1
        LDY 2
        SSR                     ; EPC = the start
        LDX 1
        LDY 5
        SSR                     ; SMODE = user
        NORMSEL
        CLR
        SBK
        SPG
        LD2 K_T1, K_T0
        RTE

sys_putc:
        ENTER
        LD K_A
        COUT
        LEAVE

sys_puts:
        ENTER
        MOVM k_sp, K_P
        MOVM k_sp+1, K_P+1
        CALL i_puts
        LEAVE

sys_putsi:
        ENTER
        SAVERET k_sp            ; CALL: the string is at the return address
        LD k_sp+1
        EQI hi(u_rte)
        PSH
        LD k_sp
        EQI lo(u_rte)
        POPY
        AND
        IFNZ                    ; SYS: it follows the SYS, at EPC
            LDY 1
            GSR
            ST k_sp
            LDY 2
            GSR
            ST k_sp+1
            CALL i_puts
            LD k_sp             ; the program resumes after the NUL
            LDY 1
            SSR
            LD k_sp+1
            LDY 2
            SSR
            STI k_sp, lo(u_rte)
            STI k_sp+1, hi(u_rte)
        ELSE
            CALL i_puts
        ENDIF
        LD k_sp+1               ; return after the NUL, with X = K_A
        PSH
        LD k_sp
        PSH
        LEAVE

sys_puthex:
        ENTER
        STI K_LAST, 0
        MOVM k_h, K_A
        CALL i_puthex
        LEAVE

sys_putdec:
        ENTER
        STI K_LAST, 0
        MOVM k_n, K_A
        STI k_n+1, 0
        CALL i_putdec16
        LEAVE

sys_putdec16:
        ENTER
        STI K_LAST, 0
        MOVM k_n, K_N
        MOVM k_n+1, K_N+1
        CALL i_putdec16
        LEAVE

; read a line into the caller's RAM at K_P (in the caller's bank),
; at most K_B characters (clipped to LINEMAX); X, K_A <- length
sys_readln:
        ENTER
        LD k_con
        IFNZ                    ; the OS line editor (k_edline, flags 0)
            LD K_SAVBANK
            SBK
            STI K_A, 0
            JP k_edline
        ENDIF
        MOVM k_max, K_B
        LTI LINEMAX+1
        IFZ
            STI k_max, LINEMAX
        ENDIF
        MOVM K_T0, K_P          ; the buffer: max characters and the NUL
        LD k_max
        INC
        ST K_T1
        CALL u_chkbuf
        IFNZ
            STI K_A, 0          ; rejected: nothing read
            STI K_B, 0
            LEAVE
        ENDIF
        CALL i_readln
        STI K_LAST, LF          ; the editor ended the line
        MOVM K_T0, K_P          ; destination pointer (common RAM)
        STI K_T1, k_line        ; source pointer
        DO
            LD K_T1
            RDX                 ; byte from the kernel window
            PSH
            LD K_SAVBANK
            SBK
            POP
            STP K_T0            ; ... into the caller's window
            PSH
            LDX K_BANK
            SBK
            INCM K_T0
            INCM K_T1
            POP
        WHILENZ                 ; copied up to and including the NUL
        MOVM K_A, k_len
        STI K_B, CR             ; the key that ended the line, as k_edline
        LEAVE

; X <- 0 if the caller's buffer K_T0 .. K_T0+K_T1-1 (K_T1 >= 1) is usable,
; else E_RANGE: it must not wrap around, must not reach the kernel cells
; $70-$7F (also through bank 1, which shows the common area in the
; window) and must not lie in a kernel bank's window (spec/kernel.md 3.1).
; In the core so that the monitor path checks buffers too; the OS calls it.
u_chkbuf:
        LD2 K_T0, K_T1
        ADD
        DEC
        PSH                     ; last address
        LD K_T0
        POPY
        PSHY
        XCH
        LTU                     ; last < first: wraps around
        IFNZ
            POP
            LDX E_RANGE
            RET
        ENDIF
        LD K_T0
        LTI $80
        IFNZ                    ; common RAM: below $70
            POP
            GTI $6F
            IFNZ
                LDX E_RANGE
            ENDIF
            RET                 ; (X = 0 from GTI when fine)
        ENDIF
        LD K_SAVBANK
        EQI 1
        IFNZ                    ; bank 1 = the common area again
            POP
            GTI $EF
            IFNZ
                LDX E_RANGE
            ENDIF
            RET
        ENDIF
        POP
        LD K_SAVBANK
        LTI APP_BANKS
        PSH
        LD K_SAVBANK            ; extended RAM: 128-254 (255 is the OS's)
        XORI $80
        LTI OSX_BANK-$80
        POPY
        BOR
        IFNZ
            CLR                 ; an application bank
            RET
        ENDIF
        LD K_SAVBANK
        EQI SH_BANK
        IFNZ                    ; the shell's own buffers, for the OS's own
            LD K_RUN            ; calls only: not while a program runs
            IFZ
                RET             ; (X = 0)
            ENDIF
        ENDIF
        LDX E_RANGE
        RET

; X <- E_RANGE if a program made this call with a kernel bank selected
; (56-63, 255), whose RAM it may not read; else 0.  The calls that read the
; caller's RAM above $7F check it first.
u_callbank:
        LD K_RUN
        IFNZ
            LD K_SAVBANK
            SUBI APP_BANKS
            LTI 8
            PSH
            LD K_SAVBANK
            EQI OSX_BANK
            POPY
            BOR
            IFNZ
                LDX E_RANGE
                RET
            ENDIF
        ENDIF
        CLR
        RET

; X, K_A <- FLASH[(K_B & 7) : K_P]
sys_fread:
        ENTER
        LD K_B
        GTI 7
        IFNZ                    ; no such page
            STI K_B, $FF
            STI K_A, 0
            LEAVE
        ENDIF
        LD K_B
        SPG
        LD2 K_P+1, K_P
        LPM
        ST K_A
        CLR
        SPG
        LEAVE

; program K_A at page K_B : K_P.  Page 7 (RAW_PAGE) only; 1-6 hold the
; file system.  Flash can only clear bits: erase first.
; X, K_A <- 0 ok, E_RANGE another page, E_IO the byte does not read back
sys_fwrite:
        ENTER
        LD K_B
        EQI RAW_PAGE
        IFZ
            STI K_A, E_RANGE
            LEAVE
        ENDIF
        LD K_B
        SPG
        LD K_A
        PSH
        LD2 K_P+1, K_P
        SPM                     ; pops the byte, waits for the flash
        LD2 K_P+1, K_P
        LPM
        PSH
        LD K_A
        POPY
        EQU
        NOTB                    ; 0 if the byte reads back
        SWN                     ; -> 0 or $10 (E_IO)
        ST K_A
        CLR
        SPG
        LEAVE

; erase the 4 KiB sector holding page K_B : K_P.  Page 7 only.
; X, K_A <- 0 ok, E_RANGE another page
sys_ferase:
        ENTER
        LD K_B
        EQI RAW_PAGE
        IFZ
            STI K_A, E_RANGE
            LEAVE
        ENDIF
        LD K_B
        SPG
        LD2 K_P+1, K_P
        SER                     ; waits about 25 ms
        CLR
        SPG
        STI K_A, 0
        LEAVE

sys_kbhit:
        CLR                     ; PAGE 0
        SPG
        IEM
        NOTB
        ST K_A
        RET

sys_version:
        CLR                     ; PAGE 0
        SPG
        STI K_P, lo(k_name)
        STI K_P+1, hi(k_name)
        STI K_A, K_VERSION
        RET

k_name: .asciz "GP8K"

; ============================================================================
; Shell
; ============================================================================
shell:
        LDX K_BANK              ; known state after errors and app exits
        SBK
        CLR
        SPG
        EMP
        PUTI '>'
        STI k_max, LINEMAX
        CALL i_readln
        LD k_len
        BZ shell
        LD k_line
        ORI $20                 ; commands are case-insensitive
        ST k_cmd
        STI k_pos, k_line+1
        CALL i_parsehex         ; optional argument -> k_arg, k_nd
        LD k_cmd
        EQI 'r'
        BNZ cmd_run
        LD k_cmd
        EQI 'l'
        BNZ cmd_load
        LD k_cmd
        EQI 'd'
        BNZ cmd_dump
        LD k_cmd
        EQI 'e'
        BNZ cmd_erase
        LD k_cmd
        EQI 'i'
        BNZ cmd_info
        LD k_cmd
        EQI 'h'
        BNZ cmd_help
        LD k_cmd
        EQI 'o'
        BNZ cmd_os
        LD k_cmd
        EQI '?'
        BNZ cmd_help
        MSGLN "? try h"
        JP shell

cmd_help:                       ; the text is the OS's, at OS_HELP
        CALL i_hasos
        BZ cmd_run.none
        STI k_sp, lo(OS_HELP)
        STI k_sp+1, hi(OS_HELP)
        CALL i_puts
        JP shell

cmd_os:
        CALL i_hasos
        BZ cmd_run.none
        STI k_reason, 3         ; (no boot message)
        JP os_enter

cmd_info:
        MSG "GP8K "
        LDX K_VERSION
        SWN
        ANDI $0F
        ADDI '0'
        OUT
        PUTI '.'
        LDX K_VERSION
        ANDI $0F
        ADDI '0'
        OUT
        MSG " resets "
        MOVM k_n, k_boots
        STI k_n+1, 0
        CALL i_putdec16
        PUTI LF
        MSG "app "
        LPMI APP_START
        EQI $FF
        IFZ
            MSG "@6000"
        ELSE
            MSG "none"
        ENDIF
        MSG " exit "
        MOVM k_h, K_EXITCODE
        CALL i_puthex
        PUTI LF
        JP shell

; ---- r [addr]: run an application ------------------------------------------
cmd_run:
        LD k_nd
        IFZ
            STI k_arg, lo(APP_START)
            STI k_arg+1, hi(APP_START)
            STI k_arg+2, 0
        ENDIF
        LD k_arg+2              ; code runs from page 0 only
        BNZ .bad
        LD k_arg+1
        LTI hi(APP_START)
        BNZ .bad                ; not into the kernel
        LD2 k_arg+1, k_arg
        LPM
        EQI $FF                 ; erased flash = no program
        BNZ .none
        MOVM K_T0, k_arg
        MOVM K_T1, k_arg+1
        STI K_RUN, 1
        STI K_EXITCODE, 0
        STI K_LAST, LF
        PUTI FF                 ; the app gets a clean screen
        J u_start
.bad:
        MSGLN "bad address"
        JP shell
.none:                          ; (also o, when there is no OS)
        MSGLN "not installed"
        JP shell

; ---- d addr: dump 12 bytes of flash (page:addr) ------------------------------
cmd_dump:
        LD k_arg+2
        GTI 7
        BNZ cmd_run.bad
        STI k_i, 3
        DO
            LD k_arg+2
            ADDI '0'
            OUT
            PUTI ':'
            MOVM k_h, k_arg+1
            CALL i_puthex
            MOVM k_h, k_arg
            CALL i_puthex
            STI k_cnt, 4
            DO
                PUTI ' '
                LD k_arg+2
                SPG
                LD2 k_arg+1, k_arg
                LPM
                ST k_h
                CLR
                SPG
                CALL i_puthex
                INCM k_arg      ; advance page:addr (20 bits)
                IFZ
                    INCM k_arg+1
                    IFZ
                        INCM k_arg+2
                        EQI 8   ; past the end of the flash: stop
                        BNZ .end
                    ENDIF
                ENDIF
                DECM k_cnt
            WHILENZ
            PUTI LF
            DECM k_i
        WHILENZ
        JP shell
.end:   PUTI LF
        JP shell

; ---- e addr: erase a 4 KiB sector --------------------------------------------
cmd_erase:
        LD k_nd
        BZ cmd_run.bad
        CALL i_chkaddr
        BNZ cmd_run.bad
        LD k_arg+2
        SPG
        LD2 k_arg+1, k_arg
        SER
        CLR
        SPG
        MSGLN "erased"
        JP shell

; X <- 0 if page k_arg+2 : k_arg+1 may be written, 1 if it is the core
; (page 0, $0000-$0FFF) or beyond the flash (page > 7).  Everything else,
; including the system area, can be rewritten: that is how a damaged
; system is reinstalled.
i_chkaddr:
        LD k_arg+2
        GTI 7
        IFNZ
            RET                 ; X = 1
        ENDIF
        LD k_arg+2
        IFNZ
            CLR
            RET
        ENDIF
        LD k_arg+1
        LTI hi(OS_START)
        RET

; ---- l: Intel HEX loader ---------------------------------------------------------
; Records (":LLAAAATT<data>CC") are read from the input; everything between
; records is ignored, ESC aborts.  Types: 00 data, 01 end, 04 extended
; linear address (selects page 0-7; it must have 2 data bytes); others
; are ignored.  Every flash
; sector touched is erased the first time it is touched.  Page 0 below
; $1000 (the kernel) is refused.  One '.' is echoed per record.
cmd_load:
        MSGLN "send HEX, ESC=abort"
        STI k_i, 16
        STI k_ptr, k_erased
        DO                      ; no sector erased yet
            LD k_ptr
            ZAPX
            INCM k_ptr
            DECM k_i
        WHILENZ
        STI k_lpage, 0
        STI k_cnt, 0
        STI k_cnt+1, 0
.record:
        DO                      ; wait for ':'
            INP
            ST k_ch
            EQI ESC
            BNZ .abort
            LD k_ch
            EQI ':'
        WHILEZ
        STI k_sum, 0
        CALL i_gethex
        ST k_rlen
        CALL i_gethex
        ST k_radr+1
        CALL i_gethex
        ST k_radr
        CALL i_gethex
        ST k_rtype
        LD k_rlen
        GTI LINEMAX
        BNZ .toolong
        STI k_ptr, k_line
        MOVM k_i, k_rlen
        DO                      ; data bytes -> k_line
            LD k_i
            BREAKZ
            CALL i_gethex
            STP k_ptr
            INCM k_ptr
            DECM k_i
        FOREVER
        CALL i_gethex           ; checksum: all bytes sum to 0
        LD k_sum
        BNZ .badsum
        LD k_rtype
        BZ .data
        LD k_rtype
        EQI 1
        BNZ .end
        LD k_rtype
        EQI 4
        BZ .next                ; other types: ignored
        LD k_rlen               ; two data bytes, the upper address
        EQI 2                   ; word: the page (0-7)
        BZ .badpage
        LD k_line
        BNZ .badpage
        LD k_line+1
        GTI 7
        BNZ .badpage
        MOVM k_lpage, k_line+1
        J .next
.badpage:
        MSGLN "\nbad page"
        J .skipline

.data:
        STI k_ptr, k_line
        DO
            LD k_rlen
            BREAKZ
            MOVM k_arg, k_radr
            MOVM k_arg+1, k_radr+1
            MOVM k_arg+2, k_lpage
            CALL i_chkaddr
            BNZ .protected
            ; sector = page*16 + addr_hi>>4 ; bit k_sec&7 of k_erased[k_sec>>3]
            LD k_lpage
            SWN
            PSH
            LD k_radr+1
            SWN
            ANDI $0F
            POPY
            BOR
            ST k_sec
            SHR
            SHR
            SHR
            ADDI k_erased
            ST k_i              ; k_i = address of the bitmap byte
            LD k_sec
            ANDI 7
            LOOKUP16 k_bits
            PSH                 ; bit mask
            LD k_i
            RDX
            POPY
            PSHY                ; keep the mask
            AND
            IFZ                 ; not yet erased in this load
                LD k_lpage
                SPG
                LD2 k_radr+1, k_radr
                SER
                LD k_i          ; mark it: RAM[k_i] |= mask
                RDX
                POPY
                BOR
                STP k_i
            ELSE
                POP             ; drop the mask
            ENDIF
            LD k_lpage
            SPG
            LDP k_ptr           ; data byte
            PSH
            LD2 k_radr+1, k_radr
            SPM
            LDP k_ptr           ; verify
            PSH
            LD2 k_radr+1, k_radr
            LPM
            POPY
            EQU
            BZ .verify
            CLR
            SPG
            INC16 k_radr        ; X = 0 only when it passed $FFFF: the
            BNZS .inc           ; record goes on at the start of the next
            INCM k_lpage        ; page (above 7: refused by i_chkaddr)
.inc:       INC16 k_cnt
            INCM k_ptr
            DECM k_rlen
        FOREVER
.next:
        CLR
        SPG
        PUTI '.'
        J .record

.end:
        CLI                     ; drop the rest of the file (line ends)
        PUTI LF
        MSG "loaded "
        MOVM k_n, k_cnt
        MOVM k_n+1, k_cnt+1
        CALL i_putdec16
        MSGLN " bytes"
        JP shell
.abort:
        MSGLN "\naborted"
        J .flush
.toolong:
        MSGLN "\nrecord too long"
        J .skipline
.badsum:
        MSGLN "\nchecksum error"
        J .skipline
.protected:
        MSGLN "\nprotected address"
        J .skipline
.verify:
        MSGLN "\nverify error"
; After an error, the rest of the record must not reach the shell: it can
; spell a command (D and E are hex digits). Discard input up to the end of
; the line, which may still be arriving, then whatever else is queued.
; k_ch is the last byte read; a byte below $10 (such as CR or LF) ends the
; line.
.skipline:
        LD k_ch
.skip:
        LTI $10
        BNZ .flush
        INP
        BNZ .skip               ; keeps X; a NUL ends the line too
.flush:
        CLI
        JP shell

; X <- byte from two hex characters of input; adds it to k_sum.
; A non-hex character aborts the load (the shell empties the stack).
i_gethex:
        INP
        ST k_ch
        CALL i_hexval
        ST k_dv
        EQI $FF
        BNZ .bad
        LD k_dv
        SWN
        ST k_h
        INP
        ST k_ch
        CALL i_hexval
        ST k_dv
        EQI $FF
        BNZ .bad
        LD2 k_h, k_dv
        BOR
        ST k_h
        LD k_sum
        PSH
        LD k_h
        POPY
        ADD
        ST k_sum
        LD k_h
        RET
.bad:
        MSGLN "\nbad hex digit"
        J cmd_load.skipline

; ---- tables ------------------------------------------------------------------
        .align 16
k_hexdigits:
        .ascii "0123456789ABCDEF"
k_bits: .db 1, 2, 4, 8, 16, 32, 64, 128, 0, 0, 0, 0, 0, 0, 0, 0

kernel_end:
        .assert kernel_end <= OS_START, "kernel does not fit the loader sector"

; ============================================================================
; The resident operating system: file system, console, viewer and shell
; ============================================================================
        .include "fscalls.asm"
os_fs_start = OS_START
        .include "fs.asm"
os_fs_end:
os_console_start:
        .include "console.asm"
os_console_end:
os_view_start:
        .include "view.asm"
os_view_end:
os_shell_start:
        .include "shell.asm"
        .include "inspect.asm"
os_shell_end:
os_end:
        .assert os_end <= APP_START, "system area overflow"
