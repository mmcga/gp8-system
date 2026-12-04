; ============================================================================
; fscalls.asm - file-system / process system calls and the OS entry points
;
; Every call: FSENTER (save the caller's BANK, select FS_BANK), work,
; FSLEAVE (result in X and K_A, PAGE 0, caller's BANK restored).  SEL is
; never changed.  Paths and buffers are addresses in the caller's RAM as
; seen with the caller's BANK.
; ============================================================================

; ---- entry vectors and call table ($1000) ------------------------------------
        .org OS_MAGIC
        .ascii "GPOS"
        .org OS_BOOT
        JP os_boot
        .org OS_RETURN
        JP os_return
        .org f_open
        JP sys_fopen
        .org f_close
        JP sys_fclose
        .org f_getc
        JP sys_fgetc
        .org f_putc
        JP sys_fputc
        .org f_gets
        JP sys_fgets
        .org f_delete
        JP sys_fdelete
        .org f_rename
        JP sys_frename
        .org f_mkdir
        JP sys_fmkdir
        .org f_readdir
        JP sys_freaddir
        .org f_stat
        JP sys_fstat
        .org f_chdir
        JP sys_fchdir
        .org f_getcwd
        JP sys_fgetcwd
        .org f_free
        JP sys_ffree
        .org k_getargs
        JP sys_getargs
        .org k_exec
        JP sys_exec
        .org f_puts
        JP sys_fputs
        .org f_seek
        JP sys_fseek
        .org k_edline
        JP sys_edline
        .org k_script
        JP sys_script
        .org k_uptime
        JP sys_uptime
        .org f_read
        JP sys_fileread
        .org f_write
        JP sys_filewrite

; X <- 0 if K_A is a handle open for writing (H_WRITE, H_REPL), else
; the error: a program's kernel bank (u_callbank: f_write and f_puts read
; the caller's RAM), no file system, a bad handle, not open for writing
fs_wrhandle:
        CALL u_callbank
        IFNZ
            RET
        ENDIF
        LD fs_ok
        IFZ
            LDX E_NOFS
            RET
        ENDIF
        CALL fs_gethandle
        IFNZ
            RET
        ENDIF
        LD w_mode
        LTI H_WRITE
        IFNZ
            LDX E_BADF
            RET
        ENDIF
        CLR
        RET

        .assert $ <= OS_CONPUT, "OS call table overflow"
        .org OS_CONPUT
        JP con_put
        .org OS_LOADED+2        ; (OS_LOADED: erased in the flash)
        ; The disassembler's mnemonics need a 256-byte boundary: right here
        ; it costs 8 bytes, wherever the code around it grows.
        .include "dis_tables.inc"
        .assert $ <= OS_HELP, "disassembler table overlaps OS_HELP"
        .org OS_HELP
        .db "r[addr] run  l load", LF
        .db "d addr dump  i info", LF
        .db "e addr erase sector", LF
        .db "o = back to the OS", LF, 0

; k_uptime: read the tick's cells until the hundredths did not change
; meanwhile (a tick between two reads)
sys_uptime:
        CLR                     ; PAGE 0, as every call returns with
        SPG
        GBK
        ST K_SAVBANK
        LDX OSX_BANK
        SBK
        DO
            LD K_TICKS
            ST K_A
            LD K_SECS
            ST K_N
            LD K_SECS+1
            ST K_N+1
            LD K_SECS+2
            ST K_P
            LD K_SECS+3
            ST K_P+1
            LD K_TICKS
            PSH
            LD K_A
            POPY
            EQU
        WHILEZ
        LEAVE

; k_script: K_P = path of a script in the caller's RAM (cut after PATH_MAX
; characters).  The shell runs its lines, one before each prompt.  The
; core's i_script starts it, as booting does for /autoexec.
sys_script:
        CLR                     ; PAGE 0, as every call returns with
        SPG
        GBK
        ST K_SAVBANK
        CALL u_callbank         ; a program's kernel bank: refused
        IFNZ
            ST K_A
            RET
        ENDIF
        STI K_T0, sc_path
        DO
            LD K_SAVBANK
            SBK
            LDP K_P
            PSH
            LDX OSX_BANK
            SBK
            POP
            STP K_T0
            BREAKZ
            INCM K_P
            INCM K_T0
            EQI sc_path+PATH_MAX
        WHILEZ
        CLR
        STP K_T0
        CALL i_script
        LD K_SAVBANK
        SBK
        CLR
        ST K_A
        RET

; ---- boot / return ---------------------------------------------------------------

os_boot:                        ; from the core: K_A = why (0 power-on,
        LD K_A                  ; 1 RESET, 2 RESET stopped a program,
        PSH                     ; 3 back from the monitor)
        LDX CON_BANK
        SBK
        CALL con_init
        KPRINTLN "GP8K OS 2.1  help: ?"
        LDX FS_BANK
        SBK
        CALL fs_mount           ; (never writes: works with WRITE off)
        IFNZ
            KPRINTLN "no file system: format"
        ENDIF
        POP
        PSH
        EQI 2
        IFNZ
            KPRINTLN "*program stopped by RESET"
        ENDIF
        POP
        EQI 1
        IFNZ
            KPRINTLN "*restarted (RESET)"
        ENDIF
        JP sh_start

os_return:                      ; from the core when a program ended
        LDX MEDIA_BANK          ; text mode, sound off
        SBK
        CLR
        ST VIDEO_MODE
        ST AUDIO_CONTROL
        LDX FS_BANK
        SBK
        CALL fs_closeall
        LDX CON_BANK            ; the screen as the console knows it
        SBK                     ; (programs that drew with raw OUT)
        CALL con_redraw
        STI con_ch, 0           ; cursor off
        CALL el_cursor
        LD con_col              ; finish the program's last line
        PSH
        LD con_pend
        POPY
        BOR
        IFNZ
            CALL con_newline
            CALL con_sync
        ENDIF
        LDX K_BANK              ; a fault: say which, where, and on what
        SBK
        LD k_fault
        IFNZ
            KPRINT "APPLICATION FAULT F0"
            LD k_fault
            ANDI $0F
            PSH
            ADDI '0'
            KPUTC
            KPUTI ' '
            POP
            PSH
            LOOKUP16 os_fnames
            ST K_P
            STI K_P+1, hi(os_fname)
            KCALL k_puts
            KNEWLINE
            POP
            IFZ                 ; a bad SYS: point at it, not past it
                DEC16 k_fpc
                DEC16 k_fpc
            ENDIF
            KPRINT "PC "
            LD k_fpc+1
            KPUTHEX
            LD k_fpc
            KPUTHEX
            KPRINT "  ADDR "
            LD k_fadr+1
            KPUTHEX
            LD k_fadr
            KPUTHEX
            KNEWLINE
            JP sh_start
        ENDIF
        LDX SH_BANK
        SBK
        LD K_LAST               ; a program that printed something has
        EQI $FF                 ; reported its own errors
        IFNZ
            LD K_EXITCODE
            IFNZ
                KPRINT "exit "
                MOVM K_A, K_EXITCODE
                CALL k_puthex
                KNEWLINE
            ENDIF
        ENDIF
        JP sh_start

; the faults' names, for the report: the low bytes of the strings, by
; fault number (0: a SYS with no such call)
        .align 16
os_fnames:
        .db lo(os_f0), lo(os_f1), lo(os_f2), lo(os_f3), lo(os_f4)
        .db lo(os_f5), lo(os_f6), lo(os_f7), lo(os_f8), lo(os_f9)
os_fname:
os_f0:  .asciz "call"
os_f1:  .asciz "pop"
os_f2:  .asciz "push"
os_f3:  .asciz "flash"
os_f4:  .asciz "opcode"
os_f5:  .asciz "state"
os_f6:  .asciz "write"
os_f7:  .asciz "read"
os_f8:  .asciz "fetch"
os_f9:  .asciz "kernel"
        .assert hi(os_fname) == hi($), "the fault names cross a page"

; start the application at K_T1:K_T0 (arguments already in os_args)
os_launch:
        NORMSEL
        LDX CON_BANK            ; programs start with the cursor hidden
        SBK
        STI con_ch, 0
        CALL el_cursor
        STI K_RUN, 1
        STI K_EXITCODE, 0
        STI K_LAST, $FF         ; (nothing printed yet)
        JP u_start              ; in user mode

; ---- open / close / read / write ---------------------------------------------------

sys_fopen:
        CALL fs_enter           ; (E_NOFS unless mounted)
        LD K_A                  ; mode 0 = read, 1 = write; nothing else
        GTI 1
        IFNZ
            LDX E_INVAL
            FSLEAVE
        ENDIF
        LD K_A
        IFNZ
            CALL fs_prepare     ; (a write follows)
        ENDIF
        CALL h_flush
        STI fs_h, 0             ; find a free handle
        DO
            CALL h_load
            LD w_mode
            BREAKZ
            INCM fs_h
            EQI NHANDLES
            IFNZ
                LDX E_MFILE
                FSLEAVE
            ENDIF
        FOREVER
        MOVM K_T0, K_P
        CALL fs_lookup
        ERRLEAVE
        LD K_A
        BNZ .write
        ; ---- read
        LD fs_found
        IFZ
            LDX E_NOENT
            FSLEAVE
        ENDIF
        LD fs_ttype
        EQI T_FILE
        IFZ
            LDX E_ISDIR
            FSLEAVE
        ENDIF
        CALL fs_isopen
        IFNZ
            LD fs_u
            GTI H_READ          ; open for writing (H_WRITE, H_REPL)
            IFNZ
                LDX E_BUSY
                FSLEAVE
            ENDIF
        ENDIF
        CALL fs_entof
        RDE EN_FIRST
        ST w_sec
        MOVM w_id, fs_tid
        STI w_mode, H_READ
        LD w_sec
        EQI $FF
        IFZ
            MOVM fs_s, w_sec
            CALL fs_chksec
            IFZ
                LDX E_IO        ; a broken file
                FSLEAVE
            ENDIF
            CALL fs_size        ; readable sectors (loops cut)
            LD fs_nsec
            DEC
            ST w_cnt
            CALL fs_loadend
        ENDIF
        J .done
.write:
        LD fs_found
        IFNZ                    ; exists: replaced at f_close (fs_commit)
            LD fs_ttype
            EQI T_FILE
            IFZ
                LDX E_ISDIR
                FSLEAVE
            ENDIF
            CALL fs_isopen
            IFNZ
                LDX E_BUSY
                FSLEAVE
            ENDIF
            MOVM fs_eid, fs_tid ; (the old contents stay until then)
            STI fs_wmode, H_REPL
        ELSE
            LD fs_hasname
            IFZ
                LDX E_NOENT
                FSLEAVE
            ENDIF
            CALL fs_newid
            MOVM fs_epar, fs_par
            STI fs_etype, T_FILE
            STI fs_efirst, $FF
            CALL fs_newent
            ERRLEAVE
            STI fs_wmode, H_WRITE
        ENDIF
        MOVM w_id, fs_eid
        MOVM w_mode, fs_wmode
        STI w_first, $FF
        STI w_sec, $FF
        STI w_offl, lo(DATA_OFF)
        STI w_offh, hi(DATA_OFF)
.done:
        CALL h_save
        MOVM fs_cur, fs_h       ; w_blk holds it now
        MOVM K_B, fs_h
        CLR
        FSLEAVE

sys_fclose:
        CALL fs_enter           ; (E_NOFS unless mounted)
        CALL fs_gethandle
        ERRLEAVE
        CALL fs_close
        FSLEAVE

; the end of every file-system call (FSLEAVE): X = K_A, PAGE 0, the
; caller's bank
; system-call prologue for the calls that need a mounted file system:
; FSENTER, then leave the call itself with E_NOFS unless mounted
fs_enter:
        GBK
        ST K_SAVBANK
        CALL u_callbank         ; E_RANGE: a program's kernel bank
        PSH
        LDX FS_BANK
        SBK
        POP
        IFZ
            LD fs_ok
            IFNZ
                RET
            ENDIF
            LDX E_NOFS
        ENDIF
        ST K_A
        POP                     ; (our return address)
        POP
fs_leave:
        CLR
        SPG
        LD K_SAVBANK
        SBK
        LD K_A
        RET

; f_getc and f_gets report their status in K_B, every error included.
; X <- 0 if K_A is a handle open for reading; else K_B <- the error (no
; file system, a bad handle, not open for reading) and X <- not 0.
fs_rdhandle:
        LD fs_ok
        IFZ
            STI K_B, E_NOFS
            RET
        ENDIF
        CALL fs_gethandle
        IFNZ
            ST K_B
            RET
        ENDIF
        LD w_mode
        EQI H_READ
        IFNZ
            CLR
            RET
        ENDIF
        STI K_B, E_BADF
        RET

; X = K_A = byte, K_B = status
sys_fgetc:
        FSENTER
        CALL fs_rdhandle
        BNZ fs_rdfail
        CALL fs_rbyte
        ST fs_v
        MOVM K_B, fs_st
        LD fs_v
        FSLEAVE

sys_fputc:
        FSENTER
        CALL fs_wrhandle
        ERRLEAVE
        MOVM fs_v, K_B
        CALL fs_wbyte
        FSLEAVE

; write K_B bytes from the caller's RAM at K_P: X = K_A = status (E_NOSPC
; when the disk filled), K_B = bytes written
sys_filewrite:
        FSENTER
        CALL fs_wrhandle
        ERRLEAVE
        MOVM fs_c0, K_P         ; (K_T0 is used by h_save)
        STI fs_j, 0
        DO
            LD2 fs_j, K_B
            EQU
            BREAKNZ
            MOVM K_T0, fs_c0
            ULDX
            ST fs_v
            CALL fs_wbyte
            BNZ .end            ; X = E_NOSPC
            INCM fs_c0
            INCM fs_j
        FOREVER
        CLR
.end:   PSH
        MOVM K_B, fs_j
        POP
        FSLEAVE

sys_fputs:
        FSENTER
        CALL fs_wrhandle
        ERRLEAVE
        MOVM fs_c0, K_P         ; (K_T0 is used by h_save)
        DO
            MOVM K_T0, fs_c0
            ULDX
            BREAKZ
            ST fs_v
            CALL fs_wbyte
            ERRLEAVE
            INCM fs_c0
        FOREVER
        CLR
        FSLEAVE

; read up to K_B (1-255) bytes into the caller's RAM at K_P: X = K_A =
; bytes read, K_B = status (E_EOF only when nothing was read, E_IO where a
; chain breaks)
sys_fileread:
        FSENTER
        CALL fs_rdhandle
        BNZ fs_rdfail
        MOVM K_T0, K_P
        MOVM K_T1, K_B
        CALL u_chkbuf
        BNZ fs_rdbad
        STI fs_j, 0
        DO
            LD2 fs_j, K_B
            EQU
            BREAKNZ
            CALL fs_rbyte
            ST fs_v
            LD fs_st
            BREAKNZ             ; end of file (or E_IO)
            LD fs_v
            USTX
            INCM fs_j
        FOREVER
        LD fs_j                 ; K_B = the status, but the end is no
        ISZ                     ; error while something was read: E_EOF
        ORI $FE                 ; (1) masked off, E_IO (16) kept
        PSH
        LD fs_st
        POPY
        AND
        ST K_B
        LD fs_j
        FSLEAVE

; read a line: X = K_A = length, K_B = status
sys_fgets:
        FSENTER
        CALL fs_rdhandle
        BNZ fs_rdfail
        MOVM K_T0, K_P          ; room for K_B characters + NUL
        LD K_B
        INC
        ST K_T1
        CALL u_chkbuf
        IFNZ
fs_rdbad:   ST K_B
fs_rdfail:                      ; (f_getc, f_gets: the error is in K_B)
            CLR
            FSLEAVE
        ENDIF
        STI fs_j, 0             ; length
        STI fs_got, 0           ; anything read? (not fs_c1: moving to
                                ; the next sector, fs_rbyte loads its count
                                ; into fs_c1:fs_c0)
        STI fs_ovf, 0           ; characters dropped?
        DO
            CALL fs_rbyte
            ST fs_v
            LD fs_st
            BREAKNZ             ; end of file (or E_IO)
            STI fs_got, 1
            LD fs_v
            EQI LF
            BREAKNZ
            LD fs_v
            EQI CR
            IFZ
                LD2 fs_j, K_B   ; room left?
                LTU
                IFNZ
                    LD fs_v
                    USTX
                    INCM fs_j
                ELSE
                    STI fs_ovf, 1
                ENDIF
            ENDIF
        FOREVER
        CLR                     ; terminate
        USTX
        MOVM K_N, fs_ovf        ; K_N = 1: the line was cut
        STI K_N+1, 0
        STI K_B, E_OK
        LD fs_got
        IFZ
            STI K_B, E_EOF
        ENDIF
        LD fs_st
        EQI E_IO
        IFNZ
            STI K_B, E_IO
        ENDIF
        LD fs_j
        FSLEAVE

; move the reader K_A to byte K_B:K_N (24 bit); beyond the end: the end
sys_fseek:
        CALL fs_enter           ; (E_NOFS unless mounted)
        CALL fs_gethandle
        ERRLEAVE
        LD w_mode
        EQI H_READ
        IFZ
            LDX E_BADF
            FSLEAVE
        ENDIF
        MOVM fs_tid, w_id       ; from the first sector
        CALL fs_entof
        RDE EN_FIRST
        ST w_sec
        EQI $FF
        IFNZ
            CLR                 ; empty file
            FSLEAVE
        ENDIF
        MOVM fs_s, w_sec        ; readable sectors after this one
        CALL fs_size            ; (loops cut)
        LD fs_nsec
        DEC
        ST w_cnt
        MOVM fs_sz, K_N         ; bytes still to skip
        MOVM fs_sz+1, K_N+1
        MOVM fs_sz+2, K_B
        DO
            MOVM fs_s, w_sec
            CALL fs_chksec
            IFZ
                STI w_sec, $FF
                LDX E_IO
                FSLEAVE
            ENDIF
            CALL fs_loadend     ; fs_c1:fs_c0 = bytes in this sector
            LD fs_sz+2          ; still to skip < count: it is here
            IFZ
                LD2 fs_sz+1, fs_c1
                LTU
                PSH
                LD2 fs_sz+1, fs_c1
                EQU
                IFNZ
                    POP
                    LD2 fs_sz, fs_c0
                    LTU
                    PSH
                ENDIF
                POP
                IFNZ
                    LD2 w_offl, fs_sz   ; offset = DATA_OFF + rest
                    ADD
                    ST w_offl
                    LD2 w_offl, fs_sz
                    LTU
                    PSH
                    LD2 w_offh, fs_sz+1
                    ADD
                    POPY
                    ADD
                    ST w_offh
                    CLR
                    FSLEAVE
                ENDIF
            ENDIF
            LD2 fs_sz, fs_c0    ; skip this sector: rest -= count
            LTU
            ST fs_k             ; borrow out of byte 0
            LD2 fs_sz, fs_c0
            SUB
            ST fs_sz
            LD2 fs_sz+1, fs_c1  ; borrow out of byte 1
            LTU
            PSH
            LD2 fs_sz+1, fs_c1
            EQU
            PSH
            LD fs_k
            POPY
            AND
            POPY
            BOR
            ST fs_m0
            LD2 fs_sz+1, fs_c1
            SUB
            PSH
            LD fs_k
            POPY
            XCH
            SUB
            ST fs_sz+1
            LD fs_sz+2
            PSH
            LD fs_m0
            POPY
            XCH
            SUB
            ST fs_sz+2
            MOVM fs_s, w_sec    ; the next sector
            RDH 1
            EQI $FF
            IFNZ                ; none: stay at the end of the file
                MOVM w_offl, w_endl
                MOVM w_offh, w_endh
                CLR
                FSLEAVE
            ENDIF
            LD w_cnt            ; the next sector must be readable
            IFZ
                STI w_sec, $FF
                LDX E_IO
                FSLEAVE
            ENDIF
            DECM w_cnt
            RDH 1
            ST w_sec
        FOREVER

; ---- names ----------------------------------------------------------------------------

sys_fdelete:
        CALL fs_enter           ; (E_NOFS unless mounted)
        CALL fs_prepare
        MOVM K_T0, K_P
        CALL fs_lookup
        ERRLEAVE
        LD fs_found
        IFZ
            LDX E_NOENT
            FSLEAVE
        ENDIF
        LD fs_tid
        IFZ
            LDX E_INVAL         ; the root
            FSLEAVE
        ENDIF
        LD2 fs_tid, fs_cwd
        EQU
        IFNZ
            LDX E_BUSY          ; the current directory
            FSLEAVE
        ENDIF
        STI fs_h, $FF
        CALL fs_isopen
        IFNZ
            LDX E_BUSY
            FSLEAVE
        ENDIF
        LD fs_ttype
        EQI T_DIR
        IFNZ
            CALL fs_haschild
            IFNZ
                LDX E_NOTEMPTY
                FSLEAVE
            ENDIF
        ENDIF
        CALL fs_entof
        RDE EN_FIRST
        ST o_first
        CALL fs_kill
        MOVM fs_s, o_first
        CALL fs_freechain       ; (directories: first = $FF, nothing)
        CLR
        FSLEAVE

; rename / move K_P -> K_N
sys_frename:
        CALL fs_enter           ; (E_NOFS unless mounted)
        CALL fs_prepare
        MOVM K_T0, K_P
        CALL fs_lookup
        ERRLEAVE
        LD fs_found
        IFZ
            LDX E_NOENT
            FSLEAVE
        ENDIF
        LD fs_tid
        IFZ
            LDX E_INVAL
            FSLEAVE
        ENDIF
        STI fs_h, $FF
        CALL fs_isopen
        IFNZ
            LDX E_BUSY
            FSLEAVE
        ENDIF
        MOVM o_id, fs_tid
        CALL fs_entof
        RDE EN_TYPE
        ST o_type
        RDE EN_FIRST
        ST o_first
        MOVM K_T0, K_N          ; the destination
        CALL fs_lookup
        ERRLEAVE
        LD fs_found
        IFNZ
            LD fs_ttype
            EQI T_DIR
            IFZ                 ; an existing file
                LD2 fs_tid, o_id
                EQU
                IFNZ
                    CLR         ; renamed to itself
                    FSLEAVE
                ENDIF
                LDX E_EXIST
                FSLEAVE
            ENDIF
            LD2 fs_tid, o_id    ; a directory: move into it, same name
            EQU
            IFNZ
                CLR             ; "mv d d" or "mv d ."
                FSLEAVE
            ENDIF
            MOVM fs_par, fs_tid
            MOVM fs_tid, o_id
            CALL fs_entof
            CALL fs_getname
            CALL fs_find
            IFNZ
                RDE EN_ID
                PSH
                LD o_id
                POPY
                EQU
                IFNZ
                    CLR         ; already there
                    FSLEAVE
                ENDIF
                LDX E_EXIST
                FSLEAVE
            ENDIF
        ELSE
            LD fs_hasname
            IFZ
                LDX E_NOENT
                FSLEAVE
            ENDIF
        ENDIF
        ; fs_par = new directory, fs_name = new name
        LD o_type
        EQI T_DIR
        IFNZ                    ; a directory must not go into itself
            ST fs_u             ; (X = 1) at most 255 steps: a longer
            MOVM fs_tid, fs_par ; chain of parents is a damaged table's
            DO
                INCM fs_u
                BZ .inval
                LD2 fs_tid, o_id
                EQU
                IFNZ
.inval:             LDX E_INVAL
                    FSLEAVE
                ENDIF
                LD fs_tid
                BREAKZ
                CALL fs_parent
                ST fs_tid
            FOREVER
        ENDIF
        MOVM fs_eid, o_id
        MOVM fs_epar, fs_par
        MOVM fs_etype, o_type
        MOVM fs_efirst, o_first
        CALL fs_newent
        ERRLEAVE
        MOVM fs_excl, fs_slot   ; kill the old entry
        MOVM fs_tid, o_id
        CALL fs_byid
        CALL fs_kill
        STI fs_excl, 0
        CLR
        FSLEAVE

sys_fmkdir:
        CALL fs_enter           ; (E_NOFS unless mounted)
        CALL fs_prepare
        MOVM K_T0, K_P
        CALL fs_lookup
        ERRLEAVE
        LD fs_found
        IFNZ
            LDX E_EXIST
            FSLEAVE
        ENDIF
        LD fs_hasname
        IFZ
            LDX E_NOENT
            FSLEAVE
        ENDIF
        CALL fs_newid
        MOVM fs_epar, fs_par
        STI fs_etype, T_DIR
        STI fs_efirst, $FF
        CALL fs_newent
        FSLEAVE

; ---- directories ------------------------------------------------------------------------

sys_freaddir:
        CALL fs_enter           ; (E_NOFS unless mounted)
        MOVM K_T0, K_N          ; the 17-byte info buffer must fit
        STI K_T1, FI_LEN
        CALL u_chkbuf
        ERRLEAVE
        MOVM K_T0, K_P
        CALL fs_lookup
        ERRLEAVE
        LD fs_found
        IFZ
            LDX E_NOENT
            FSLEAVE
        ENDIF
        LD fs_ttype
        EQI T_DIR
        IFZ
            LDX E_NOTDIR
            FSLEAVE
        ENDIF
        MOVM fs_par, fs_tid     ; the directory
        MOVM fs_slot, K_A       ; cursor
        IFZ
            STI fs_slot, 1
        ENDIF
        DO
            LD fs_slot          ; (cursor may be past the end)
            PSH
            LD fs_free
            POPY
            XCH
            LTU                 ; slot < free ?
            BREAKZ
            CALL fs_islive
            IFNZ
                RDE EN_PAR
                PSH
                LD fs_par
                POPY
                EQU
                IFNZ
                    RDE EN_ID
                    ST fs_tid
                    CALL fs_info
                    LD fs_slot
                    INC
                    ST K_B
                    CLR
                    FSLEAVE
                ENDIF
            ENDIF
            INCM fs_slot
        FOREVER
        MOVM K_B, fs_slot
        LDX E_EOF
        FSLEAVE

sys_fstat:
        CALL fs_enter           ; (E_NOFS unless mounted)
        MOVM K_T0, K_N          ; the 17-byte info buffer must fit
        STI K_T1, FI_LEN
        CALL u_chkbuf
        ERRLEAVE
        MOVM K_T0, K_P
        CALL fs_lookup
        ERRLEAVE
        LD fs_found
        IFZ
            LDX E_NOENT
            FSLEAVE
        ENDIF
        LD fs_tid
        IFNZ
            CALL fs_entof
        ENDIF
        CALL fs_info
        CLR
        FSLEAVE

sys_fchdir:
        CALL fs_enter           ; (E_NOFS unless mounted)
        MOVM K_T0, K_P
        CALL fs_lookup
        ERRLEAVE
        LD fs_found
        IFZ
            LDX E_NOENT
            FSLEAVE
        ENDIF
        LD fs_ttype
        EQI T_DIR
        IFZ
            LDX E_NOTDIR
            FSLEAVE
        ENDIF
        MOVM fs_cwd, fs_tid
        CLR
        FSLEAVE

; the current directory as an absolute path into K_P (K_B bytes)
sys_fgetcwd:
        CALL fs_enter           ; (E_NOFS unless mounted)
        LD K_B
        IFNZ
            MOVM K_T0, K_P
            MOVM K_T1, K_B
            CALL u_chkbuf
            ERRLEAVE
        ENDIF
        MOVM K_T0, K_P
        STI fs_j, 0
        STI fs_ovf, 0
        LD fs_cwd
        IFZ
            STI fs_v, '/'
            CALL fs_cput
        ELSE
            STI fs_u, 0         ; push the slots from cwd up to the root
            MOVM fs_tid, fs_cwd ; (at most 255: a longer chain of parents
            DO                  ;  is a damaged table's, and its path,
                LD fs_tid       ;  255 bytes or more, gives E_RANGE)
                BREAKZ
                CALL fs_entof
                LD fs_slot
                PSH
                INCM fs_u
                EQI 255
                BREAKNZ
                RDE EN_PAR
                ST fs_tid
            FOREVER
            DO                  ; pop them: "/" name for each
                LD fs_u
                BREAKZ
                POP
                ST fs_slot
                CALL fs_ent
                STI fs_v, '/'
                CALL fs_cput
                CALL fs_getname
                STI fs_t, 0
                DO
                    LD fs_t
                    ADDI fs_name
                    RDX
                    BREAKZ
                    ST fs_v
                    CALL fs_cput
                    INCM fs_t
                FOREVER
                DECM fs_u
            FOREVER
        ENDIF
        LD K_B                  ; terminate if there is any room
        IFNZ
            CLR
            USTX
        ENDIF
        LD fs_ovf
        IFNZ
            LDX E_RANGE
            FSLEAVE
        ENDIF
        CLR
        FSLEAVE

; K_N <- free data sectors, K_B <- free table entries
sys_ffree:
        CALL fs_enter           ; (E_NOFS unless mounted)
        STI K_N, 0
        STI K_N+1, 0
        STI fs_s, SEC_FIRST
        DO
            RDH 0
            EQI $FF
            IFNZ
                INCM K_N
            ENDIF
            INCM fs_s
            EQI SEC_END
        WHILEZ
        STI K_B, 127
        STI fs_slot, 1
        DO
            LD2 fs_slot, fs_free
            EQU
            BREAKNZ
            CALL fs_islive
            IFNZ
                DECM K_B
            ENDIF
            INCM fs_slot
        FOREVER
        CLR
        FSLEAVE

; ---- processes ---------------------------------------------------------------------------

; copy the argument string of the running program to K_P (K_B bytes).
; X = K_A = length
sys_getargs:
        FSENTER
        LD K_B
        IFNZ
            MOVM K_T0, K_P
            MOVM K_T1, K_B
            CALL u_chkbuf
            IFNZ
                CLR             ; nothing copied
                FSLEAVE
            ENDIF
        ENDIF
        MOVM K_T0, K_P
        STI fs_c0, os_args
        STI fs_j, 0
        STI fs_ovf, 0
        DO
            MOVM K_T1, fs_c0    ; read os_args[i] in FS2_BANK
            LDX FS2_BANK
            SBK
            LDP K_T1
            PSH
            LDX FS_BANK
            SBK
            POP
            BREAKZ
            ST fs_v
            CALL fs_cput
            INCM fs_c0
        FOREVER
        LD K_B
        IFNZ
            CLR
            USTX
        ENDIF
        LD fs_j
        FSLEAVE

; copy the caller's string at K_N (0 = none) into os_args
x_setargs:
        LD K_N
        IFZ
            LDX FS2_BANK
            SBK
            STI os_args, 0
            LDX FS_BANK
            SBK
            RET
        ENDIF
        MOVM K_T0, K_N
        STI fs_c0, os_args
        STI fs_j, SH_ARGMAX
        DO
            ULDX
            PSH
            MOVM K_T1, fs_c0
            LDX FS2_BANK
            SBK
            POP
            STP K_T1
            PSH
            LDX FS_BANK
            SBK
            POP
            BREAKZ
            INCM K_T0
            INCM fs_c0
            DECM fs_j
            IFZ                 ; too long: cut
                MOVM K_T1, fs_c0
                LDX FS2_BANK
                SBK
                CLR
                STP K_T1
                LDX FS_BANK
                SBK
                BREAK
            ENDIF
        FOREVER
        RET

x_lo    = x_load
x_hi    = x_load+1
x_al    = x_a
x_ah    = x_a+1

; run the program file K_P with arguments K_N
sys_exec:
        CALL fs_enter           ; (E_NOFS unless mounted)
        MOVM K_T0, K_P
        CALL fs_lookup
        ERRLEAVE
        LD fs_found
        IFZ
            LDX E_NOENT
            FSLEAVE
        ENDIF
        LD fs_ttype
        EQI T_DIR
        IFNZ
            LDX E_ISDIR
            FSLEAVE
        ENDIF
        STI fs_h, $FF
        CALL fs_isopen          ; (also writes back the cached handle:
        IFNZ                    ;  w_blk becomes the program reader)
            LDX E_BUSY
            FSLEAVE
        ENDIF
        CALL x_open             ; header -> x_lo/x_hi, size -> fs_sz
        ERRLEAVE
        ; Loaded from this very entry?  Entries are never rewritten: a
        ; changed file gets a new slot (and compaction a new generation).
        ; The mark is kept in the code RAM, which power-on and every
        ; reprogramming reload from the flash ($FF: none); the monitor and
        ; format clear it.
        CLR
        SPG
        LPMI OS_LOADED
        PSH
        LD fs_gen
        POPY
        EQU
        PSH
        LPMI OS_LOADED+1
        PSH
        LD fs_slot
        POPY
        EQU
        POPY
        AND
        IFZ
            CALL x_verify       ; every sector's checksum, before anything
            ERRLEAVE            ; changes
            CLR
            PSH                 ; (a RESET while loading leaves none)
            LDY lo(OS_LOADED+1)
            LDX hi(OS_LOADED)
            SCM
            CALL x_copy
            LD fs_gen
            PSH
            LDY lo(OS_LOADED)
            LDX hi(OS_LOADED)
            SCM
            LD fs_slot
            PSH
            LDY lo(OS_LOADED+1)
            LDX hi(OS_LOADED)
            SCM
        ENDIF
        CALL x_setargs
        CALL i_unhook           ; the caller's tick hook goes with it
        CALL fs_closeall        ; the caller is replaced
        MOVM K_T0, x_lo
        MOVM K_T1, x_hi
        JP os_launch

; copy the program into the code RAM at x_lo:x_hi.  x_open left the reader
; at the first code byte (w_off) of the first sector (w_sec, data end
; w_end) and fs_nsec readable sectors.  Each sector goes through the stack
; in whole 256-byte pages: pass 1 pushes its bytes from the last down to
; offset $200, the bytes before w_off (the sector header, and the program
; header in the first sector) are dropped, and pass 2 pops the rest into
; the code RAM from x_a up.  So that pass 2 ends on a page boundary, x_pad
; filler bytes are pushed first; they land after the sector's data, where
; the next sector is copied or the program has ended.
x_copy:
        MOVM x_al, x_lo
        MOVM x_ah, x_hi
        MOVM fs_u, fs_nsec
.sec:
        SPL                     ; the depth pass 2 returns to
        ST x_d
        SPH
        ST x_d+1
        LD2 w_offl, w_endl      ; filler = lo(w_off) - lo(w_end) - lo(x_a)
        SUB
        SEL
        LDR x_al
        SEL
        SUB
        ST x_pad
        IFNZ
            DO
                PSH
                DEC
            WHILENZ
        ENDIF
        MOVM fs_s, w_sec
        CALL fs_sec             ; PAGE, fs_shi
        LD2 fs_shi, w_endh
        ADD
        ST x_h                  ; the page holding w_end
        LD w_endl
        BNZ .p1                 ; (0: w_end starts a page)
.p1page:
        DECM x_h
        CLR                     ; the whole page
.p1:    DEC                     ; pass 1: X = index, Y = page, then byte
        SEL
        LDR x_h
        LPM
        PSH
        LDX .p1 - .p1end
        SEL
        JNZ
.p1end:
        LD x_h
        ANDI $0F
        EQI hi(DATA_OFF)
        BZ .p1page
        LD w_offl               ; drop the headers
        DO
            POPY
            DEC
        WHILENZ
        MOVM x_h, x_ah
.p2check:
        SPH                     ; done when the depth is back at x_d
        PSH
        LD x_d+1
        POPY
        EQU
        IFNZ
            SPL
            PSH
            LD x_d
            POPY
            EQU
        ENDIF
        IFZ
            LD x_al             ; (then 0: whole pages)
.p2:        SEL                 ; pass 2: X = index, Y = page
            LDR x_h
            SCM
            LDX .p2 - .p2end
            SEL
            INC
            JNZ
.p2end:
            INCM x_h
            CLR
            ST x_al
            J .p2check
        ENDIF
        LD x_pad                ; x_a <- the end of the data: the filler
        NEG                     ; ends on the page boundary x_h:00
        ST x_al
        IFNZ
            DECM x_h
        ENDIF
        MOVM x_ah, x_h
        DECM fs_u
        IFNZ
            LD fs_shi           ; the next sector (PAGE is still this one's)
            LDY 1
            LPM
            ST w_sec
            CALL fs_loadend
            J .sec
        ENDIF
        RET

; X <- 0 if every sector of the program reader w_blk (fs_nsec of them,
; from w_sec) checks out, else E_IO
x_verify:
        MOVM fs_s, w_sec
        MOVM x_h, fs_nsec
        DO
            CALL fs_verify
            IFNZ
                RET             ; (X = E_IO)
            ENDIF
            RDH 1
            ST fs_s
            DECM x_h
        WHILENZ
        RET

; open the program at fs_tid as reader w_blk, read the 4-byte header
; "G8" lo hi.  fs_sz <- number of code bytes.  X <- E_OK / E_NOEXEC / E_IO
x_open:
        CALL fs_entof
        RDE EN_FIRST
        ST w_sec
        ST fs_s
        EQI $FF
        BNZ .noexec
        CALL fs_chksec
        IFZ
            LDX E_IO
            RET
        ENDIF
        CALL fs_size
        IFZ                     ; a broken chain: never run part of a program
            LDX E_IO
            RET
        ENDIF
        LD fs_nsec
        DEC
        ST w_cnt
        CALL fs_loadend
        MOVM fs_s, w_sec        ; a damaged header is E_IO, not E_NOEXEC
        CALL fs_verify
        IFNZ
            RET
        ENDIF
        CALL fs_rbyte
        EQI 'G'
        BZ .noexec
        CALL fs_rbyte
        EQI '8'
        BZ .noexec
        CALL fs_rbyte
        ST x_lo
        CALL fs_rbyte
        ST x_hi
        LTI hi(APP_START)       ; must load into the application area
        BNZ .noexec
        LD fs_sz                ; n = size - 4
        LTI 4
        PSH
        LD fs_sz
        SUBI 4
        ST fs_sz
        LD fs_sz+1
        POPY
        SUB
        ST fs_sz+1
        LD fs_sz+2              ; (files < 4 bytes failed above)
        BNZ .noexec
        LD2 fs_sz, fs_sz+1
        BOR
        BZ .noexec              ; no code
        ; fits?  n <= $10000 - load  <=>  !(limit < n), limit = -load
        LD x_lo
        NEG
        ST fs_c0                ; limit low
        LD x_lo
        ISZ                     ; borrow into the high byte unless lo = 0
        NOTB
        PSH
        LD x_hi
        NOT
        INC                     ; -hi
        POPY
        SUB
        ST fs_c1                ; limit high (hi >= $80: never 0 here)
        LD2 fs_c1, fs_sz+1      ; limit < n ?
        LTU
        BNZ .noexec
        LD2 fs_c1, fs_sz+1
        EQU
        IFNZ
            LD2 fs_c0, fs_sz
            LTU
            BNZ .noexec
        ENDIF
        CLR
        RET
.noexec:
        LDX E_NOEXEC
        RET
