; ============================================================================
; fs.asm - GPFS, the GP8K flash file system (internal routines)
;
; On-flash format (data-flash pages 1-6 = sectors 16-111, 4 KiB each):
;
;   sectors 16/17  file table; one is active, the other is the target of a
;                  compaction.  Slot 0 = header "GPFS" + generation byte.
;                  Slots 1-127 = 32-byte entries:
;                    +0 state   $FF free, $55 live, $00 dead
;                    +1 id      1-254, stable for the life of the file
;                    +2 parent  id of the directory (0 = root)
;                    +3 type    T_FILE / T_DIR
;                    +4 first   first data sector, $FF = none (empty file)
;                    +8 name    12 bytes, NUL padded
;                  Entries are appended; rename/truncate write a new entry
;                  and kill the old one.  A full table is compacted into
;                  the other sector.
;   sectors 18-111 data.  +0 $55 allocated, +1 next sector ($FF = last),
;                  +2/+3 number of data bytes (LE, $FFFF = not finalized),
;                  +4..+515 $FF markers (bit i clear: data byte i is $FF),
;                  +516..4095 data (3580 bytes).  A free sector is erased.
;                  +$1C4/+$1C5 checksum, +$1C6 $55 once it is written (the
;                  seal): see fs_csum.  Unsealed sectors are not checked.
;   (spec/kernel.md §6 describes the format in full.)
;
; Every flash byte is programmed at most once between erases, so no RAM
; copy of a sector is ever needed.  Mounting repairs what a RESET in the
; middle of an update leaves behind (fs_check).
;
; RAM: bank FS_BANK (state, path buffer) and FS2_BANK (handle table, map).
; Internal routines run with BANK = FS_BANK and leave PAGE undefined; the
; system-call exit (FSLEAVE) restores PAGE 0 and the caller's bank.
; Safety: every erase goes through fs_erase / fs_taberase, which set PAGE
; themselves, so a stray PAGE can never erase program flash.
; ============================================================================

TAB_PAGE  = 1                   ; both table sectors are in page 1
SEC_FIRST = 18
SEC_END   = 112
NSEC      = SEC_END - SEC_FIRST ; 94 data sectors
EN_STATE   = 0
EN_ID      = 1
EN_PAR     = 2
EN_TYPE    = 3
EN_FIRST   = 4
EN_NAME   = 8
ST_LIVE   = $55
NHANDLES  = 4
DATA_OFF  = $0204               ; data start: header (4) + $FF markers (512)
DATA_MAX  = $1000 - DATA_OFF    ; 3580 data bytes per sector
MAP_END   = 4 + DATA_MAX/8      ; last byte of the marker bitmap ($1C3)
CS_A      = $1C4                ; the checksum (fs_csum), after the markers
CS_B      = $1C5
CS_SEAL   = $1C6                ; $55: the checksum is written
SEALED    = $55
H_READ    = 1
H_WRITE   = 2
H_REPL    = 3                   ; writing new contents for an existing file

        .pool fs                ; ---- bank FS_BANK -------------------------
        .var fs_ok              ; 1 = mounted
        .var fs_tab             ; active table: 0 (sector 16) or 1 (17)
        .var fs_gen             ; its generation
        .var fs_cwd             ; current directory id
        .var fs_lastid          ; last id handed out
        .var fs_free            ; first never-used table slot (128 = full)
        .var fs_rot             ; next-fit pointer for sector allocation
        .var fs_slot            ; current table slot ...
        .var fs_ahi             ; ... and its flash address (page 1)
        .var fs_alo
        .var fs_s               ; current data sector ...
        .var fs_shi             ; ... high address byte of its start
        .var fs_path, PATH_MAX+1
        .var fs_pp              ; pointer into fs_path
        .var fs_name, NAME_MAX+1
        .var fs_par             ; resolve: directory holding the last name
        .var fs_found           ; resolve: 1 = target exists
        .var fs_tid             ; resolve: target id (0 = root)
        .var fs_ttype           ; resolve: target type
        .var fs_hasname         ; resolve: 1 = path ends in a plain name
        .var fs_i
        .var fs_j
        .var fs_t
        .var fs_u
        .var fs_v               ; byte argument
        .var fs_x               ; USTX: the byte to store
        .var fs_ka              ; fs_csum: the two sums
        .var fs_kb
        .var fs_kp, 2           ; ... the data pointer
        .var fs_kn, 2           ; ... bytes left
        .var fs_vsec            ; the last sector fs_verify passed ($FF none)
        .var fs_st              ; status of fs_rbyte
        .var fs_c0
        .var fs_c1
        .var fs_ovf
        .var fs_got             ; f_gets: anything read (fs_rbyte keeps it)
        .var fs_excl            ; slot to skip in fs_byid (0 = none)
        .var fs_h               ; current handle number
        .var fs_cur             ; handle cached in w_blk ($FF = none)
        .var fs_rep             ; repairs pending (REP_*)
        .var fs_ign, 4          ; superseded entries (slots) to ignore
        .var fs_nign
        .var fs_old             ; the older table sector (REP_TAB)
        .var fs_wr              ; fs_walk: 1 = repair, 0 = only note
        .var fs_m0              ; scratch
        .var fs_m1
        .var fs_k
        .var fs_mask
        .var fs_nsec            ; fs_size: readable sectors
        .var w_blk, 8           ; working copy of a handle
w_mode  = w_blk
w_id    = w_blk+1
w_sec   = w_blk+2
w_off   = w_blk+3               ; offset in the sector (DATA_OFF..4096)
w_offl  = w_blk+3
w_offh  = w_blk+4
w_endl  = w_blk+5               ; read: end offset in this sector
w_endh  = w_blk+6
w_cnt   = w_blk+7               ; read: readable sectors left after this one
w_first = w_blk+5               ; H_REPL: first sector of the new contents
        .var fs_eid             ; fs_newent arguments
        .var fs_epar
        .var fs_etype
        .var fs_efirst
        .var fs_sz, 3           ; file size (24 bit)
        .var fs_sh, 4           ; shared by calls that never run together:
o_id    = fs_sh                 ; rename: the entry being moved
o_type  = fs_sh+1
o_first = fs_sh+2               ; (also fs_commit, f_delete)
fs_wmode = fs_sh+3              ; f_open: H_WRITE or H_REPL
x_d     = fs_sh                 ; exec: stack depth before a sector (2)
x_pad   = fs_sh+2               ; exec: filler bytes after a sector
x_h     = fs_sh+3               ; exec: page being copied
        .var x_load, 2          ; exec: load address
        .var x_a, 2             ; exec: code RAM address of the next sector
        .pool fs2               ; ---- bank FS2_BANK ------------------------
        .var fs_hand, NHANDLES*8
        .var fs_refmap, 16      ; fs_check: one bit per sector
        .var os_args, SH_ARGMAX+1 ; arguments of the running program
        .pool main
SH_ARGMAX = 47

; ---- macros -------------------------------------------------------------------

.macro FSENTER                  ; system-call prologue
        GBK
        ST K_SAVBANK
        LDX FS_BANK
        SBK
.endm

.macro FSLEAVE                  ; X = result: K_A <- X, PAGE 0, caller's bank
        ST K_A
        J fs_leave              ; (one copy of the rest)
.endm

.macro ERRLEAVE                 ; X != 0: leave with that error
        IFNZ
            FSLEAVE
        ENDIF
.endm

.macro YX                       ; Y <- X
        SEL
        CPY
        SEL
.endm

.macro RDE f                    ; X <- field f of the entry at fs_ahi:fs_alo
        LDX TAB_PAGE
        SPG
        LD fs_alo
    .if \f
        ADDI \f
    .endif
        PSH
        LD fs_ahi
        POPY
        LPM
.endm

.macro WRE f                    ; program field f of the entry <- X
        PSH
        LDX TAB_PAGE
        SPG
        LD fs_alo
    .if \f
        ADDI \f
    .endif
        PSH
        LD fs_ahi
        POPY
        SPM
.endm

.macro RDH k                    ; X <- header byte k of sector fs_s
        CALL fs_sec
        LD fs_shi
        LDY \k
        LPM
.endm

.macro WRH k                    ; program header byte k of sector fs_s <- X
        PSH
        CALL fs_sec
        LD fs_shi
        LDY \k
        SPM
.endm

.macro PUTAT base               ; RAM[base + RAM[fs_i]] <- X  (X kept)
        PSH
        LD fs_i
        ADDI \base
        YX
        POP
        WRI
.endm

.macro USTX                     ; caller RAM[K_T0] <- X; K_T0++
        ST fs_x                 ; (CALL itself clobbers X)
        CALL fs_ustx
.endm

.macro ULDX                     ; X <- caller RAM[K_T0]
        LD K_SAVBANK
        SBK
        LDP K_T0
        PSH
        LDX FS_BANK
        SBK
        POP
.endm

; ============================================================================
; Table and sector addressing
; ============================================================================

; fs_ahi:fs_alo <- address of table slot fs_slot (active table)
fs_ent:
        LD fs_slot
        ANDI 7
        SWN
        DBL                     ; (slot & 7) * 32
        ST fs_alo
        LD fs_slot
        SHR
        SHR
        SHR
        PSH
        LD fs_tab
        SWN
        POPY
        BOR                     ; tab<<4 | slot>>3
        ST fs_ahi
        RET

; PAGE <- page of sector fs_s, fs_shi <- (fs_s & 15) << 4
fs_sec:
        LD fs_s
        SWN
        ANDI $0F
        SPG
        LD fs_s
        SWN
        ANDI $F0
        ST fs_shi
        RET

; erase data/table sector fs_s (page 1-6 only)
fs_erase:
        STI fs_vsec, $FF        ; (it may be this one)
        LD fs_s
        LTI 16
        IFNZ
            RET                 ; never below page 1
        ENDIF
        LD fs_s
        LTI SEC_END
        IFZ
            RET                 ; never page 7
        ENDIF
        CALL fs_sec
        LD fs_shi
        LDY 0
        SER
        RET

; erase table sector X... : table fs_t (0/1)
fs_taberase:
        LD fs_t
        ANDI 1
        ADDI 16
        ST fs_s
        J fs_erase

; X <- 1 if entry fs_slot is live (fs_ahi/fs_alo set) and not superseded
fs_islive:
        CALL fs_ent
        RDE EN_STATE
        EQI ST_LIVE
        IFZ
            RET
        ENDIF
        LD fs_nign
        IFZ
            LDX 1
            RET
        ENDIF
        CALL fs_ignored
        NOTB
        RET

; X <- 1 if the entry name equals fs_name (12 bytes)
fs_namecmp:
        LDX TAB_PAGE
        SPG
        STI fs_i, 0
        DO
            LD fs_alo
            ADDI EN_NAME
            PSH
            LD fs_i
            POPY
            ADD
            PSH
            LD fs_ahi
            POPY
            LPM
            PSH
            LD fs_i
            ADDI fs_name
            RDX
            POPY
            EQU
            IFZ
                RET             ; X = 0
            ENDIF
            INCM fs_i
            EQI NAME_MAX
        WHILEZ
        LDX 1
        RET

; fs_name <- name of the entry at fs_ahi:fs_alo
fs_getname:
        LDX TAB_PAGE
        SPG
        STI fs_i, 0
        DO
            LD fs_alo
            ADDI EN_NAME
            PSH
            LD fs_i
            POPY
            ADD
            PSH
            LD fs_ahi
            POPY
            LPM
            PUTAT fs_name
            INCM fs_i
            EQI NAME_MAX
        WHILEZ
        STI fs_name+NAME_MAX, 0
        RET

; fs_slot <- live entry in directory fs_par named fs_name; X = slot or 0
fs_find:
        STI fs_slot, 1
        DO
            LD2 fs_slot, fs_free
            EQU
            BREAKNZ
            CALL fs_islive
            IFNZ
                RDE EN_PAR
                PSH
                LD fs_par
                POPY
                EQU
                IFNZ
                    CALL fs_namecmp
                    IFNZ
                        LD fs_slot
                        RET
                    ENDIF
                ENDIF
            ENDIF
            INCM fs_slot
        FOREVER
        STI fs_slot, 0
        RET

; fs_slot <- live entry with id fs_tid, not slot fs_excl; X = slot or 0
fs_byid:
        STI fs_slot, 1
        DO
            LD2 fs_slot, fs_free
            EQU
            BREAKNZ
            CALL fs_islive
            IFNZ
                RDE EN_ID
                PSH
                LD fs_tid
                POPY
                EQU
                IFNZ
                    LD2 fs_slot, fs_excl
                    EQU
                    IFZ
                        LD fs_slot
                        RET
                    ENDIF
                ENDIF
            ENDIF
            INCM fs_slot
        FOREVER
        STI fs_slot, 0
        RET

; X <- parent id of directory fs_tid (root: 0)
fs_parent:
        LD fs_tid
        IFZ
            RET
        ENDIF
        STI fs_excl, 0
        CALL fs_byid
        IFZ
            RET
        ENDIF
        RDE EN_PAR
        RET

; X <- 1 if directory fs_tid has a live child
fs_haschild:
        STI fs_slot, 1
        DO
            LD2 fs_slot, fs_free
            EQU
            BREAKNZ
            CALL fs_islive
            IFNZ
                RDE EN_PAR
                PSH
                LD fs_tid
                POPY
                EQU
                IFNZ
                    RET
                ENDIF
            ENDIF
            INCM fs_slot
        FOREVER
        CLR
        RET

; ============================================================================
; Paths
; ============================================================================

; copy the caller's string at RAM[K_T0] (caller's bank) to fs_path
; X <- E_OK or E_NAME (too long)
fs_getpath:
        STI fs_i, 0
        DO
            ULDX
            PUTAT fs_path
            BREAKZ
            INCM K_T0
            INCM fs_i
            EQI PATH_MAX+1
            IFNZ
                STI fs_path, 0
                LDX E_NAME
                RET
            ENDIF
        FOREVER
        CLR
        RET

; copy the next path component (at fs_pp) into fs_name, NUL padded;
; fs_pp moves past it.  X <- E_OK or E_NAME
fs_comp:
        STI fs_i, 0
        DO
            CLR
            PUTAT fs_name
            INCM fs_i
            EQI NAME_MAX+1
        WHILEZ
        STI fs_i, 0
        DO
            LDP fs_pp
            BREAKZ
            EQI '/'
            BREAKNZ
            LD fs_i
            EQI NAME_MAX
            IFNZ
                LDX E_NAME      ; too long
                RET
            ENDIF
            LDP fs_pp
            LTI $21             ; no control characters or spaces
            IFNZ
                LDX E_NAME
                RET
            ENDIF
            LDP fs_pp
            GTI $7E
            IFNZ
                LDX E_NAME
                RET
            ENDIF
            LDP fs_pp
            PUTAT fs_name
            INCM fs_i
            INCM fs_pp
        FOREVER
        CLR
        RET

; resolve fs_path.  X <- E_OK, or E_NOENT (a directory on the way is
; missing), E_NOTDIR or E_NAME.  On E_OK:
;   fs_found   1: the target exists: fs_tid (0 = root), fs_ttype
;   fs_hasname 1: the path ends in a name: fs_par = its directory and
;              fs_name = the name (so a missing target can be created)
fs_resolve:
        STI fs_pp, fs_path
        LD fs_path
        EQI '/'
        IFNZ
            STI fs_tid, 0
        ELSE
            MOVM fs_tid, fs_cwd
        ENDIF
        STI fs_found, 1
        STI fs_ttype, T_DIR
        STI fs_hasname, 0
        DO
            DO                  ; skip slashes
                LDP fs_pp
                EQI '/'
                BREAKZ
                INCM fs_pp
            FOREVER
            LDP fs_pp
            BREAKZ              ; end of the path
            LD fs_found         ; a component follows: what we have so
            IFZ                 ; far must be an existing directory
                LDX E_NOENT
                RET
            ENDIF
            LD fs_ttype
            EQI T_DIR
            IFZ
                LDX E_NOTDIR
                RET
            ENDIF
            CALL fs_comp
            IFNZ
                RET
            ENDIF
            STI fs_hasname, 0
            LD fs_name          ; "." or ".."?
            EQI '.'
            IFNZ
                LD fs_name+1
                IFZ
                    J .next     ; "."
                ENDIF
                EQI '.'
                IFNZ
                    LD fs_name+2
                    IFZ         ; ".."
                        CALL fs_parent
                        ST fs_tid
                        J .next
                    ENDIF
                ENDIF
            ENDIF
            MOVM fs_par, fs_tid ; a plain name
            STI fs_hasname, 1
            CALL fs_find
            IFZ
                STI fs_found, 0
            ELSE
                RDE EN_ID
                ST fs_tid
                RDE EN_TYPE
                ST fs_ttype
            ENDIF
.next:
        FOREVER
        CLR
        RET

; copy the caller's path at RAM[K_T0] and resolve it (X = error)
fs_lookup:
        CALL fs_getpath
        IFNZ
            RET
        ENDIF
        J fs_resolve

; fs_slot, fs_ahi/alo <- entry of fs_tid (fs_tid != 0)
fs_entof:
        STI fs_excl, 0
        J fs_byid

; ============================================================================
; Table updates
; ============================================================================

; fs_slot <- first free slot, X = slot or 0 if the table is full
fs_freeslot:
        DO
            LD fs_free
            EQI 128
            IFNZ
                CLR
                ST fs_slot
                RET
            ENDIF
            MOVM fs_slot, fs_free
            CALL fs_ent
            RDE EN_STATE
            EQI $FF
            IFNZ
                RDE EN_ID
                EQI $FF
                IFNZ
                    LD fs_slot
                    RET
                ENDIF
                CLR             ; half-written by an interrupted update:
                WRE EN_STATE     ; kill it and skip
            ENDIF
            INCM fs_free
        FOREVER

; write a new live entry: fs_eid, fs_epar, fs_etype, fs_efirst, fs_name.
; fs_slot <- its slot.  X <- E_OK / E_NOSPC.  May compact the table.
fs_newent:
        CALL fs_freeslot
        IFZ
            CALL fs_compact
            CALL fs_freeslot
            IFZ
                LDX E_NOSPC
                RET
            ENDIF
        ENDIF
        LD fs_eid
        WRE EN_ID
        LD fs_epar
        WRE EN_PAR
        LD fs_etype
        WRE EN_TYPE
        LD fs_efirst
        WRE EN_FIRST
        STI fs_i, 0
        DO
            LD fs_i             ; program name byte i
            ADDI fs_name
            RDX
            PSH
            LD fs_alo
            ADDI EN_NAME
            PSH
            LD fs_i
            POPY
            ADD
            PSH
            LD fs_ahi
            POPY
            SPM
            INCM fs_i
            EQI NAME_MAX
        WHILEZ
        LDX ST_LIVE             ; commit
        WRE EN_STATE
        INCM fs_free
        CLR
        RET

; mark entry fs_slot dead
fs_kill:
        CALL fs_ent
        CLR
        WRE EN_STATE
        RET

; fs_eid <- an unused id
fs_newid:
        DO
            INCM fs_lastid
            EQI 255
            IFNZ
                STI fs_lastid, 1
            ENDIF
            MOVM fs_tid, fs_lastid
            CALL fs_entof
        WHILENZ                 ; in use: try the next one
        MOVM fs_eid, fs_lastid
        RET

; copy the live entries into the other table sector, then switch to it
fs_compact:
        LD fs_tab
        XORI 1
        ST fs_t
        CALL fs_taberase
        STI fs_j, 1             ; destination slot
        STI fs_slot, 1
        DO
            LD2 fs_slot, fs_free
            EQU
            BREAKNZ
            CALL fs_islive
            IFNZ
                STI fs_i, 1
                DO              ; bytes 1..31 first, the state last
                    CALL .copy
                    INCM fs_i
                    EQI 32
                WHILEZ
                STI fs_i, 0
                CALL .copy
                INCM fs_j
            ENDIF
            INCM fs_slot
        FOREVER
        INCM fs_gen             ; header of the new table
        LD fs_tab
        XORI 1
        ST fs_tab
        STI fs_slot, 0
        CALL fs_ent
        LDX 'G'
        WRE 0
        LDX 'P'
        WRE 1
        LDX 'F'
        WRE 2
        LDX 'S'
        WRE 3
        LD fs_gen
        WRE 4
        LD fs_tab               ; erase the old table
        XORI 1
        ST fs_t
        CALL fs_taberase
        MOVM fs_free, fs_j
        RET
; byte fs_i of slot fs_slot (active table) -> slot fs_j (the other table)
.copy:
        LDX TAB_PAGE
        SPG
        LD fs_alo
        PSH
        LD fs_i
        POPY
        ADD
        PSH
        LD fs_ahi
        POPY
        LPM                     ; X = byte
        PSH
        EQI $FF
        IFNZ
            POP                 ; erased already: nothing to program
            RET
        ENDIF
        LD fs_j                 ; destination low byte
        ANDI 7
        SWN
        DBL
        PSH
        LD fs_i
        POPY
        ADD
        PSH
        LD fs_j                 ; destination high byte
        SHR
        SHR
        SHR
        PSH
        LD fs_tab
        XORI 1
        SWN
        POPY
        BOR
        POPY
        SPM                     ; pops the data byte
        RET

; ============================================================================
; Sectors
; ============================================================================

; X <- 1 if fs_s is a data sector number
fs_secok:
        LD fs_s
        LTI SEC_FIRST
        IFNZ
            CLR
            RET
        ENDIF
        LD fs_s
        LTI SEC_END
        RET

; allocate a data sector (next fit).  fs_s <- sector, X <- E_OK / E_NOSPC
fs_alloc:
        STI fs_u, NSEC
        MOVM fs_s, fs_rot
        DO
            RDH 0
            EQI $FF
            IFNZ
                LDX ST_LIVE
                WRH 0           ; mark allocated
                LD fs_s
                INC
                ST fs_rot
                EQI SEC_END
                IFNZ
                    STI fs_rot, SEC_FIRST
                ENDIF
                CLR
                RET
            ENDIF
            INCM fs_s
            EQI SEC_END
            IFNZ
                STI fs_s, SEC_FIRST
            ENDIF
            DECM fs_u
        WHILENZ
        LDX E_NOSPC
        RET

; erase the chain of sectors starting at fs_s; nothing while there is
; damage (the chain may run into another file's sectors)
fs_freechain:
        LD fs_rep
        ANDI REP_BAD
        IFNZ
            RET
        ENDIF
        STI fs_u, NSEC
        DO
            CALL fs_secok
            BREAKZ
            RDH 1
            ST fs_t             ; next
            CALL fs_erase
            MOVM fs_s, fs_t
            DECM fs_u
        WHILENZ
        RET

; fs_c1:fs_c0 <- number of data bytes in sector fs_s (read-only).
; A sector whose count was never written ($FFFF: the file was not closed,
; e.g. RESET) is measured: its data ends after the last byte that is not
; $FF or that is a $FF data byte (its bit in the marker bitmap is clear).
fs_count:
        RDH 3
        ST fs_c1
        RDH 2
        ST fs_c0
        LD fs_c1
        EQI $FF
        IFZ                     ; written: at most DATA_MAX (a larger count
            LD fs_c1            ; is damage; reading stops at the sector's
            GTI hi(DATA_MAX)    ; end, and a sealed sector fails its sums)
            PSH
            LD fs_c1
            EQI hi(DATA_MAX)
            PSH
            LD fs_c0
            GTI lo(DATA_MAX)
            POPY
            AND
            POPY
            BOR
            IFNZ
                STI fs_c0, lo(DATA_MAX)
                STI fs_c1, hi(DATA_MAX)
            ENDIF
            RET
        ENDIF
        STI fs_c0, 0
        STI fs_c1, 0
        STI fs_i, $FF           ; data: offsets $0FFF down to DATA_OFF
        STI fs_t, $0F
        DO
            LD fs_t
            EQI hi(DATA_OFF)
            IFNZ
                LD fs_i
                EQI lo(DATA_OFF)-1
                BREAKNZ
            ENDIF
            LD2 fs_shi, fs_t
            BOR
            SEL
            LDR fs_i
            SEL
            LPM
            EQI $FF
            IFZ                 ; count = offset + 1 - DATA_OFF
                LD fs_i
                LTI lo(DATA_OFF)-1
                PSH
                LD fs_i
                SUBI lo(DATA_OFF)-1
                ST fs_c0
                LD fs_t
                SUBI hi(DATA_OFF)
                POPY
                SUB
                ST fs_c1
                BREAK
            ENDIF
            LD fs_i
            IFZ
                DECM fs_t
            ENDIF
            DECM fs_i
        FOREVER
        STI fs_i, lo(MAP_END)   ; markers: bytes MAP_END down to 4
        STI fs_t, hi(MAP_END)
        DO
            LD fs_t
            IFZ
                LD fs_i
                EQI 3
                BREAKNZ
            ENDIF
            LD2 fs_shi, fs_t
            BOR
            SEL
            LDR fs_i
            SEL
            LPM
            ST fs_k
            EQI $FF
            IFZ                 ; the highest clear bit is the last $FF byte
                STI fs_m0, 8    ; bits above it + 1
                DO
                    LD fs_k
                    ROL
                    ST fs_k
                    BTS
                    BREAKZ
                    DECM fs_m0
                FOREVER
                ; n = (offset - 4) * 8 + m0
                LD fs_i
                LTI 4
                PSH
                LD fs_i
                SUBI 4
                ST fs_k
                LD fs_t
                POPY
                SUB             ; (offset - 4) high byte (0 or 1)
                DBL
                DBL
                DBL             ; * 8
                PSH
                LD fs_k
                SHR
                SHR
                SHR
                SHR
                SHR
                POPY
                BOR
                ST fs_m1        ; high byte of (offset - 4) * 8
                LD fs_k
                DBL
                DBL
                DBL
                PSH
                LD fs_m0
                POPY
                ADD
                ST fs_m0        ; low byte + bit count (1..8) ...
                LD2 fs_m0, fs_k ; ... carry when the sum wrapped below
                PSH             ; the added bit count: recompute it
                LD fs_k
                DBL
                DBL
                DBL
                POPY
                XCH
                LTU             ; new low < old low*8: carry
                PSH
                LD fs_m1
                POPY
                ADD
                ST fs_m1
                LD2 fs_c1, fs_m1    ; count = max(count, n)
                LTU
                PSH
                LD2 fs_c1, fs_m1
                EQU
                IFNZ
                    POP
                    LD2 fs_c0, fs_m0
                    LTU
                    PSH
                ENDIF
                POP
                IFNZ
                    MOVM fs_c0, fs_m0
                    MOVM fs_c1, fs_m1
                ENDIF
                BREAK
            ENDIF
            LD fs_i
            IFZ
                DECM fs_t
            ENDIF
            DECM fs_i
        FOREVER
        J fs_sec                ; (PAGE for the callers' next header reads)

; X <- 1 if fs_s is an allocated data sector
fs_chksec:
        CALL fs_secok
        IFZ
            RET
        ENDIF
        RDH 0
        EQI ST_LIVE
        RET

; fs_sz <- size of the file whose first sector is fs_s, fs_nsec <- the
; number of sectors that can be read: the walk stops at a bad sector
; number, a free sector or a sector seen before (a loop).  X <- 1 if the
; chain ended properly ($FF), 0 if it is broken
fs_size:
        STI fs_sz, 0
        STI fs_sz+1, 0
        STI fs_sz+2, 0
        STI fs_nsec, 0
        CALL fs_clrmap
        STI fs_u, NSEC
        DO
            CALL fs_chksec
            BREAKZ
            CALL fs_marked
            BREAKNZ             ; seen before: a loop
            CALL fs_mark
            INCM fs_nsec
            CALL fs_count
            LD2 fs_sz, fs_c0
            ADD
            ST fs_sz
            LD2 fs_sz, fs_c0
            LTU                 ; carry out of byte 0
            PSH
            LD fs_c1
            POPY
            ADD                 ; count high + carry (<= 14)
            ST fs_c1
            LD2 fs_sz+1, fs_c1
            ADD
            ST fs_sz+1
            LD2 fs_sz+1, fs_c1
            LTU                 ; carry out of byte 1
            PSH
            LD fs_sz+2
            POPY
            ADD
            ST fs_sz+2
            RDH 1
            ST fs_s
            DECM fs_u
        WHILENZ
        LD fs_s
        EQI $FF
        RET

; ============================================================================
; Handles (table in FS2_BANK, working copy w_blk)
; ============================================================================

h_addr:                         ; K_T0 <- address of handle fs_h
        LD fs_h
        DBL
        DBL
        DBL
        ADDI fs_hand
        ST K_T0
        RET

h_load:                         ; w_blk <- handle fs_h
        CALL h_addr
        STI K_T1, w_blk
        LDX 8
        PSH
        DO
            LDX FS2_BANK
            SBK
            LDP K_T0
            PSH
            LDX FS_BANK
            SBK
            POP
            STP K_T1
            INCM K_T0
            INCM K_T1
            POP
            DEC
            PSH
        WHILENZ
        POP
        RET

h_save:                         ; handle fs_h <- w_blk
        CALL h_addr
        STI K_T1, w_blk
        LDX 8
        PSH
        DO
            LDP K_T1
            PSH
            LDX FS2_BANK
            SBK
            POP
            STP K_T0
            LDX FS_BANK
            SBK
            INCM K_T0
            INCM K_T1
            POP
            DEC
            PSH
        WHILENZ
        POP
        RET

; write the cached handle back to the table and forget it
h_flush:
        LD fs_cur
        EQI $FF
        IFZ
            LD fs_h
            PSH
            MOVM fs_h, fs_cur
            CALL h_save
            POP
            ST fs_h
            STI fs_cur, $FF
        ENDIF
        RET

; X <- 1 if a handle other than fs_h is open on id fs_tid (fs_u <- mode)
fs_isopen:
        CALL h_flush
        STI fs_j, 0
        DO
            LD2 fs_j, fs_h
            EQU
            IFZ
                LD fs_j
                DBL
                DBL
                DBL
                ADDI fs_hand
                ST K_T0
                LDX FS2_BANK
                SBK
                LDP K_T0
                ST K_T1         ; mode (common RAM)
                INCM K_T0
                LDP K_T0        ; id
                PSH
                LDX FS_BANK
                SBK
                LD fs_tid
                POPY
                EQU
                PSH
                LD K_T1
                ISNZ
                POPY
                AND
                IFNZ
                    MOVM fs_u, K_T1
                    LDX 1
                    RET
                ENDIF
            ENDIF
            INCM fs_j
            EQI NHANDLES
        WHILEZ
        CLR
        RET

; finalise w_blk if it is writing, and put new contents in place of a
; replaced file's; mark it closed.  X <- E_OK, or E_NOSPC when the new
; contents found no table entry (the file keeps its old contents)
fs_close:
        LD w_mode
        EQI H_WRITE
        PSH
        LD w_mode
        EQI H_REPL
        POPY
        BOR
        IFNZ
            LD w_sec
            EQI $FF
            IFZ
                MOVM fs_s, w_sec
                LD w_offl       ; count = offset - DATA_OFF
                LTI lo(DATA_OFF)
                PSH             ; borrow
                LD w_offl
                SUBI lo(DATA_OFF)
                WRH 2
                LD w_offh
                SUBI hi(DATA_OFF)
                POPY
                SUB
                WRH 3
                CALL fs_seal
            ENDIF
        ENDIF
        LD w_mode
        EQI H_REPL
        IFNZ
            STI w_mode, 0
            JP fs_commit
        ENDIF
        STI w_mode, 0
        CLR
        RET

; a replaced file's new contents (from w_first) take its place: the new
; entry, with the same id, is written first, then the old one dies and its
; sectors are erased.  A RESET before the new entry leaves the old file
; (its new sectors belong to no file, and the repair erases them); one
; after it leaves two entries with this id, and the later one counts.
fs_commit:
        MOVM fs_tid, w_id
        CALL fs_entof           ; the old entry
        RDE EN_FIRST
        ST o_first
        RDE EN_PAR
        ST fs_epar
        CALL fs_getname
        MOVM fs_eid, w_id
        STI fs_etype, T_FILE
        MOVM fs_efirst, w_first
        CALL fs_newent
        IFNZ                    ; no entry: keep the old contents
            PSH
            MOVM fs_s, w_first
            CALL fs_freechain
            POP
            RET
        ENDIF
        MOVM fs_excl, fs_slot
        CALL fs_byid            ; the old entry (it may have moved)
        CALL fs_kill
        STI fs_excl, 0
        MOVM fs_s, o_first
        CALL fs_freechain
        CLR
        RET

; close every handle (application ended / exec / mount)
fs_closeall:
        CALL h_flush
        STI fs_h, 0
        DO
            CALL h_load
            CALL fs_close
            CALL h_save
            INCM fs_h
            EQI NHANDLES
        WHILEZ
        RET

; w_end <- DATA_OFF + byte count of sector w_sec; w_off <- DATA_OFF
fs_loadend:
        MOVM fs_s, w_sec
        CALL fs_count
        LD fs_c0
        ADDI lo(DATA_OFF)
        ST w_endl
        LTI lo(DATA_OFF)        ; carry
        PSH
        LD fs_c1
        ADDI hi(DATA_OFF)
        POPY
        ADD
        ST w_endh
        STI w_offl, lo(DATA_OFF)
        STI w_offh, hi(DATA_OFF)
        RET

; next byte of the reader w_blk.  X <- byte, fs_st <- E_OK / E_EOF /
; E_IO (a broken chain: a bad sector number, a free sector, or a sector
; read before - w_cnt counts the sectors fs_size found readable)
fs_rbyte:
        DO
            LD w_sec
            EQI $FF
            IFNZ
                STI fs_st, E_EOF
                CLR
                RET
            ENDIF
            LD2 w_offl, w_endl  ; at the end of this sector?
            EQU
            PSH
            LD2 w_offh, w_endh
            EQU
            POPY
            AND
            BREAKZ
            MOVM fs_s, w_sec    ; follow the chain
            RDH 1
            ST w_sec
            EQI $FF
            IFZ
                LD w_cnt        ; no readable sector left: a broken chain
                BZ .bad
                DECM w_cnt
                MOVM fs_s, w_sec
                CALL fs_chksec
                BZ .bad
                CALL fs_loadend
            ENDIF
        FOREVER
        LD2 w_sec, fs_vsec      ; a sector not checked yet: check it
        EQU                     ; before any byte of it is read
        IFZ
            MOVM fs_s, w_sec
            CALL fs_verify
            BNZ .bad
        ENDIF
        MOVM fs_s, w_sec
        CALL fs_sec
        LD2 fs_shi, w_offh
        BOR
        SEL
        LDR w_offl
        SEL
        LPM
        PSH
        INC16 w_off
        STI fs_st, E_OK
        POP
        RET
.bad:
        STI w_sec, $FF
        STI fs_st, E_IO
        CLR
        RET

; append byte fs_v to the writer w_blk.  X <- E_OK / E_NOSPC
fs_wbyte:
        LD w_sec
        EQI $FF
        IFNZ                    ; empty file: first sector
            CALL fs_alloc
            IFNZ
                PSH             ; (the jump clobbers X)
                JP fs_wfail
            ENDIF
            MOVM w_sec, fs_s
            LD w_mode
            EQI H_REPL
            IFNZ                ; new contents: their entry comes at f_close
                MOVM w_first, w_sec
            ELSE
                MOVM fs_tid, w_id   ; record it in the entry
                CALL fs_entof
                LD w_sec
                WRE EN_FIRST
            ENDIF
            STI w_offl, lo(DATA_OFF)
            STI w_offh, hi(DATA_OFF)
        ELSE
            LD w_offh
            EQI $10             ; sector full (offset 4096)?
            IFNZ
                CALL fs_alloc   ; fs_s = new sector
                IFNZ
                    PSH
                    JP fs_wfail
                ENDIF
                LD fs_s
                PSH             ; new sector
                MOVM fs_s, w_sec
                POP
                PSH
                WRH 1           ; old.next = new
                LDX lo(DATA_MAX) ; old.count = 3580
                WRH 2
                LDX hi(DATA_MAX)
                WRH 3
                CALL fs_seal
                POP
                ST w_sec
                STI w_offl, lo(DATA_OFF)
                STI w_offh, hi(DATA_OFF)
            ENDIF
        ENDIF
        MOVM fs_s, w_sec
        CALL fs_sec
        LD fs_v
        EQI $FF
        IFNZ                    ; $FF: erased already; clear its marker bit
            LD w_offl           ; index = offset - DATA_OFF
            LTI lo(DATA_OFF)
            PSH
            LD w_offl
            SUBI lo(DATA_OFF)
            ST fs_m0
            LD w_offh
            SUBI hi(DATA_OFF)
            POPY
            SUB
            ST fs_m1
            LD fs_m0            ; mask = ~(1 << (index & 7))
            ANDI 7
            ST fs_k
            STI fs_mask, 1
            DO
                LD fs_k
                BREAKZ
                LD fs_mask
                DBL
                ST fs_mask
                DECM fs_k
            FOREVER
            LD fs_m1            ; byte = 4 + index >> 3
            ANDI 7
            SWN
            DBL
            PSH
            LD fs_m0
            SHR
            SHR
            SHR
            POPY
            BOR
            ADDI 4
            ST fs_m0            ; (no carry: index >> 3 < 448 ... see hi)
            LTI 4
            PSH
            LD fs_m1
            SHR
            SHR
            SHR
            POPY
            ADD
            ST fs_m1
            LD fs_mask
            NOT
            PSH
            LD2 fs_shi, fs_m1
            BOR
            SEL
            LDR fs_m0
            SEL
            SPM
        ELSE
            LD fs_v
            PSH
            LD2 fs_shi, w_offh
            BOR
            SEL
            LDR w_offl
            SEL
            SPM
        ENDIF
        INC16 w_off
        CLR
        RET

; a write found the disk full (the error pushed).  New contents for an
; existing file are erased and the handle closed, so the old contents stay
; and f_close commits nothing (E_BADF).  A new file stays open as written.
fs_wfail:
        LD w_mode
        EQI H_REPL
        IFNZ
            MOVM fs_s, w_first
            CALL fs_freechain
            STI w_mode, 0
        ENDIF
        POP
        RET

; K_A = handle number -> fs_h, w_blk (cached: the handle's state lives in
; w_blk until another handle is used).  X <- E_OK / E_BADF
fs_gethandle:
        LD K_A
        LTI NHANDLES
        IFZ
            LDX E_BADF
            RET
        ENDIF
        LD2 K_A, fs_cur
        EQU
        IFZ
            CALL h_flush
            MOVM fs_h, K_A
            CALL h_load
            MOVM fs_cur, K_A
        ENDIF
        MOVM fs_h, K_A
        LD w_mode
        IFZ
            LDX E_BADF
            RET
        ENDIF
        CLR
        RET

; ============================================================================
; Mount, check, repair, format
;
; Mounting never writes to the flash (the WRITE switch may be off): it
; chooses the table, finds what an interrupted update left behind and
; records it in fs_rep.  Reading works around those leftovers; the first
; operation that writes (fs_prepare) repairs them.  A blank flash mounts
; as an empty file system that is formatted on the first write.
;
; Mounting also finds damage that no RESET leaves: a file whose chain links
; to a bad or free sector, loops, or runs into another file's sector
; (REP_BAD), and an entry whose directory is gone.  It names them on the
; console.  Nothing repairs them: reading a damaged file stops with E_IO
; where the chain breaks, and while there is damage no data sector is
; erased (fs_freechain, fs_walk), since an unreachable sector may hold the
; rest of a damaged file and a shared one belongs to two.  When the damaged
; files have been deleted, the next mount finds their sectors unreachable
; and the first write erases them.
; ============================================================================

REP_DUP  = 1                    ; duplicate entries (fs_ign lists the old)
REP_FIN  = 2                    ; a last sector without its byte count
REP_ORPH = 4                    ; allocated sectors that belong to no file
REP_TAB  = 8                    ; the older table sector (fs_old) is valid
REP_BAD  = 16                   ; damage: erase no data sector (kept)

; X <- 1 if table fs_t (0/1) starts with "GPFS"
fs_hdrok:
        LDX TAB_PAGE
        SPG
        LD fs_t
        SWN
        LDY 0
        LPM
        EQI 'G'
        IFZ
            RET
        ENDIF
        LD fs_t
        SWN
        LDY 1
        LPM
        EQI 'P'
        IFZ
            RET
        ENDIF
        LD fs_t
        SWN
        LDY 2
        LPM
        EQI 'F'
        IFZ
            RET
        ENDIF
        LD fs_t
        SWN
        LDY 3
        LPM
        EQI 'S'
        RET

; X <- generation byte of table fs_t
fs_hdrgen:
        LDX TAB_PAGE
        SPG
        LD fs_t
        SWN
        LDY 4
        LPM
        RET

; mount the file system.  X <- E_OK / E_NOFS.  No flash writes.
fs_mount:
        STI fs_vsec, $FF
        STI fs_ok, 0
        STI fs_rep, 0
        STI fs_nign, 0
        STI fs_cur, $FF
        STI fs_cwd, 0
        STI fs_rot, SEC_FIRST
        STI fs_t, 0
        CALL fs_hdrok
        ST fs_j                 ; table 0 valid?
        STI fs_t, 1
        CALL fs_hdrok
        ST fs_u                 ; table 1 valid?
        LD2 fs_j, fs_u
        BOR
        IFZ
            CALL fs_blank
            IFZ
                LDX E_NOFS      ; somebody else's data: format by hand
                RET
            ENDIF
            STI fs_ok, 2        ; blank: an empty volume, formatted on
            STI fs_tab, 0       ; the first write
            STI fs_gen, 0
            STI fs_free, 1
            STI fs_lastid, 0
            J .handles
        ENDIF
        LD2 fs_j, fs_u
        AND
        IFNZ                    ; both valid: a compaction was interrupted
            STI fs_t, 0
            CALL fs_hdrgen
            INC
            PSH
            STI fs_t, 1
            CALL fs_hdrgen
            POPY
            EQU                 ; gen1 = gen0 + 1: table 1 is the newer
            ST fs_tab
            XORI 1
            ST fs_old
            STI fs_rep, REP_TAB
        ELSE
            MOVM fs_tab, fs_u
        ENDIF
        MOVM fs_t, fs_tab
        CALL fs_hdrgen
        ST fs_gen
        STI fs_lastid, 0        ; first free slot, highest id
        STI fs_free, 128
        STI fs_slot, 1
        DO
            CALL fs_ent
            RDE EN_STATE
            EQI $FF
            IFNZ
                MOVM fs_free, fs_slot
                BREAK
            ENDIF
            RDE EN_STATE
            EQI ST_LIVE
            IFNZ
                RDE EN_ID
                PSH
                LD fs_lastid
                POPY
                LTU
                IFNZ
                    RDE EN_ID
                    ST fs_lastid
                ENDIF
            ENDIF
            INCM fs_slot
            EQI 128
        WHILEZ
        CALL fs_dedup
        CALL fs_lost
        STI fs_wr, 0
        CALL fs_walk
        STI fs_ok, 1
.handles:
        STI fs_h, 0
        DO                      ; all handles closed
            STI w_mode, 0
            CALL h_save
            INCM fs_h
            EQI NHANDLES
        WHILEZ
        CLR
        RET

; before any write: format a blank volume, repair what a RESET left
fs_prepare:
        LD fs_ok
        EQI 2
        IFNZ
            CALL fs_qformat
        ENDIF
        LD fs_rep
        ANDI $FF-REP_BAD
        IFNZ
            CALL fs_repair
        ENDIF
        RET

fs_repair:
        STI fs_j, 0             ; kill the superseded entries
        DO
            LD2 fs_j, fs_nign
            EQU
            BREAKNZ
            LD fs_j
            ADDI fs_ign
            RDX
            ST fs_slot
            CALL fs_kill
            INCM fs_j
        FOREVER
        STI fs_nign, 0
        STI fs_wr, 1            ; finalise counts, erase orphans
        CALL fs_walk
        LD fs_rep
        ANDI REP_TAB
        IFNZ                    ; erase the older table sector
            MOVM fs_t, fs_old
            CALL fs_taberase
        ENDIF
        LD fs_rep               ; repaired, but the damage stays
        ANDI REP_BAD
        ST fs_rep
        RET

; K_T0 <- address of the map byte of sector fs_s, K_T1 <- bit mask
fs_mapbit:
        CLR
        SPG                     ; LOOKUP16 reads page 0
        LD fs_s
        SHR
        SHR
        SHR
        ADDI fs_refmap
        ST K_T0
        LD fs_s
        ANDI 7
        LOOKUP16 k_bits
        ST K_T1
        RET

; clear the sector map
fs_clrmap:
        LDX FS2_BANK
        SBK
        STI K_T0, fs_refmap
        LDX 16
        PSH
        DO
            CLR
            STP K_T0
            INCM K_T0
            POP
            DEC
            PSH
        WHILENZ
        POP
        LDX FS_BANK
        SBK
        RET

; mark sector fs_s in the map
fs_mark:
        CALL fs_mapbit
        LDX FS2_BANK
        SBK
        LDP K_T0
        PSH
        LD K_T1
        POPY
        BOR
        STP K_T0
        LDX FS_BANK
        SBK
        RET

; X <- map bit of sector fs_s (non-zero = marked)
fs_marked:
        CALL fs_mapbit
        LDX FS2_BANK
        SBK
        LDP K_T0
        PSH
        LDX FS_BANK
        SBK
        LD K_T1
        POPY
        AND
        RET

; X <- 1 if slot fs_slot is in the ignore list (superseded entries)
fs_ignored:
        STI fs_k, 0
        DO
            LD2 fs_k, fs_nign
            EQU
            IFNZ
                CLR
                RET
            ENDIF
            LD fs_k
            ADDI fs_ign
            RDX
            PSH
            LD fs_slot
            POPY
            EQU
            IFNZ
                RET             ; X = 1
            ENDIF
            INCM fs_k
        FOREVER

; an update (rename, truncate) writes the new entry before it kills the
; old one: after a RESET in between, two live entries have the same id.
; The later one is the new one: the earlier goes on the ignore list (the
; repair kills it).  The list holds four: the kernel leaves at most one
; (one entry per update, and the first write after a mount repairs before
; it changes anything); more come only from a damaged table.
fs_dedup:
        STI fs_slot, 1
        DO
            LD2 fs_slot, fs_free
            EQU
            BREAKNZ
            CALL fs_islive
            IFNZ
                RDE EN_ID
                ST fs_tid
                MOVM fs_j, fs_slot
                DO              ; a later live entry with this id?
                    INCM fs_j
                    PSH
                    LD fs_free
                    POPY
                    EQU
                    BREAKNZ
                    LD fs_slot
                    PSH
                    MOVM fs_slot, fs_j
                    CALL fs_islive
                    IFNZ
                        RDE EN_ID
                        PSH
                        LD fs_tid
                        POPY
                        EQU
                        IFNZ
                            POP
                            ST fs_slot
                            LD fs_nign
                            LTI 4
                            IFNZ
                                LD fs_nign
                                ADDI fs_ign
                                SEL
                                CPY
                                SEL
                                LD fs_slot
                                WRI
                                INCM fs_nign
                                LD fs_rep
                                ORI REP_DUP
                                ST fs_rep
                            ENDIF
                            BREAK
                        ENDIF
                    ENDIF
                    POP
                    ST fs_slot
                FOREVER
            ENDIF
            INCM fs_slot
        FOREVER
        RET

; walk every file: mark its sectors; a last sector without a count is
; finalised (fs_wr = 1) or noted; then allocated sectors that no file
; reaches are erased (fs_wr = 1) or noted
fs_walk:
        CALL fs_clrmap
        STI fs_slot, 1
        DO
            LD2 fs_slot, fs_free
            EQU
            BREAKNZ
            CALL fs_islive
            IFNZ
                RDE EN_FIRST
                ST fs_s
                STI fs_j, NSEC
                DO              ; walk the chain
                    CALL fs_chksec
                    IFZ         ; its end ($FF), or a bad or free sector
                        LD fs_s
                        EQI $FF
                        IFZ
                            CALL fs_damage
                        ENDIF
                        BREAK
                    ENDIF
                    CALL fs_marked
                    IFNZ        ; a loop, or another file's sector
                        CALL fs_damage
                        BREAK
                    ENDIF
                    CALL fs_mark
                    RDH 1
                    EQI $FF
                    IFNZ        ; the last sector: is its count written?
                        RDH 3
                        EQI $FF
                        IFNZ
                            LD fs_wr
                            IFNZ
                                CALL fs_count
                                LD fs_c0
                                WRH 2
                                LD fs_c1
                                WRH 3
                                CALL fs_seal
                            ELSE
                                LD fs_rep
                                ORI REP_FIN
                                ST fs_rep
                            ENDIF
                        ENDIF
                    ENDIF
                    RDH 1
                    ST fs_s
                    DECM fs_j
                WHILENZ
            ENDIF
            INCM fs_slot
        FOREVER
        STI fs_s, SEC_FIRST
        DO
            RDH 0
            EQI $FF
            IFZ
                CALL fs_marked
                IFZ             ; allocated but unreachable: erased when
                    LD fs_rep   ; repairing, unless there is damage
                    ANDI REP_BAD
                    ISZ
                    PSH
                    LD fs_wr
                    POPY
                    AND
                    IFNZ
                        CALL fs_erase
                    ELSE
                        LD fs_rep
                        ORI REP_ORPH
                        ST fs_rep
                    ENDIF
                ENDIF
            ENDIF
            INCM fs_s
            EQI SEC_END
        WHILEZ
        RET

; entry fs_slot's chain is damaged: note it, and when mounting name it
fs_damage:
        LD fs_rep
        ORI REP_BAD
        ST fs_rep
        LD fs_wr
        IFZ
            KPRINT "*damaged: "
            J fs_pname
        ENDIF
        RET

; name the live entries whose directory is gone: unreachable by any path,
; but their sectors stay theirs
fs_lost:
        STI fs_slot, 1
        DO
            LD2 fs_slot, fs_free
            EQU
            BREAKNZ
            CALL fs_islive
            IFNZ
                RDE EN_PAR
                IFNZ            ; (root's entries have no entry to check)
                    ST fs_tid
                    MOVM fs_m0, fs_slot
                    CALL fs_byid
                    IFNZ
                        RDE EN_TYPE
                        EQI T_DIR
                    ENDIF
                    ST fs_m1
                    MOVM fs_slot, fs_m0
                    CALL fs_ent
                    LD fs_m1
                    IFZ
                        KPRINT "*lost: "
                        CALL fs_pname
                    ENDIF
                ENDIF
            ENDIF
            INCM fs_slot
        FOREVER
        RET

; print the name of entry fs_slot (fs_ent done) and a new line
fs_pname:
        CALL fs_getname
        STI fs_k, fs_name
        DO
            LD fs_k
            RDX
            BREAKZ
            KPUTC
            INCM fs_k
        FOREVER
        KNEWLINE
        RET

; ============================================================================
; Checksums.  A sector's count and data are summed: a = count low byte,
; b = count high byte, then for each data byte d in order a += d, b += a
; (mod 256).  They are written with its count, and the seal last, so a
; RESET in between leaves a sector that is not checked.
; ============================================================================

; fs_ka, fs_kb <- the checksum of sector fs_s (PAGE and fs_shi set).
; The loop counts the low byte of the count down, then the high byte (one
; more when the low byte is not 0), and keeps X:Y busy with LPM: the sums
; go through RAM, about 27 instructions a byte.
fs_csum:
        RDH 2
        ST fs_ka
        RDH 3
        ST fs_kb
        LD fs_c1                ; (fs_c0, fs_c1 are the callers': f_write's
        PSH                     ; source pointer, for one)
        LD fs_c0
        PSH
        CALL fs_count           ; the bytes summed: the count, at most DATA_MAX
        MOVM fs_kn, fs_c0
        MOVM fs_kn+1, fs_c1
        POP
        ST fs_c0
        POP
        ST fs_c1
        LD fs_kn+1
        PSH
        LD fs_kn
        ISNZ
        POPY
        ADD
        ST fs_kn+1              ; the high count, + 1 if the low is not 0
        LD fs_shi
        ADDI hi(DATA_OFF)
        ST fs_kp+1
        STI fs_kp, lo(DATA_OFF)
        LD2 fs_kn, fs_kn+1
        BOR
        IFZ
            RET                 ; no data
        ENDIF
.byte:  LD2 fs_kp+1, fs_kp
        LPM                     ; X = the byte
        SEL
        LDR fs_ka               ; a += byte
        ADD
        LDY fs_ka
        WRI
        SEL
        LDR fs_kb               ; b += a
        ADD
        LDY fs_kb
        WRI
        INCM fs_kp
        IFZ
            INCM fs_kp+1
        ENDIF
        DECM fs_kn
        BNZ .byte
        DECM fs_kn+1
        BNZ .byte
        RET

.macro WRS k                    ; program header byte $100+k of sector fs_s
        PSH                     ; <- X (PAGE and fs_shi set)
        LD fs_shi
        INC
        LDY \k
        SPM
.endm

; write the checksum and the seal of sector fs_s, whose count is written
fs_seal:
        CALL fs_csum
        LD fs_ka
        WRS lo(CS_A)
        LD fs_kb
        WRS lo(CS_B)
        LDX SEALED
        WRS lo(CS_SEAL)
        RET

; X <- 0 if sector fs_s checks out: the last one that did, not sealed, or
; its checksum matches; else E_IO
fs_verify:
        LD2 fs_s, fs_vsec
        EQU
        IFNZ
            CLR
            RET
        ENDIF
        CALL fs_sec
        LD fs_shi
        INC
        LDY lo(CS_SEAL)
        LPM
        EQI SEALED
        IFNZ
            CALL fs_csum
            LD fs_shi
            INC
            LDY lo(CS_A)
            LPM
            PSH
            LD fs_ka
            POPY
            EQU
            PSH
            LD fs_shi
            INC
            LDY lo(CS_B)
            LPM
            PSH
            LD fs_kb
            POPY
            EQU
            POPY
            AND
            IFZ
                LDX E_IO
                RET
            ENDIF
        ENDIF
        MOVM fs_vsec, fs_s
        CLR
        RET

; caller RAM[K_T0] <- fs_x; K_T0++ (USTX)
fs_ustx:
        LD fs_x
        PSH
        LD K_SAVBANK
        SBK
        POP
        STP K_T0
        LDX FS_BANK
        SBK
        INCM K_T0
        RET

; X <- 1 if the table sectors and all data sector headers look erased
fs_blank:
        STI fs_s, 16
        DO
            RDH 0
            EQI $FF
            IFZ
                CLR
                RET
            ENDIF
            INCM fs_s
            EQI SEC_END
        WHILEZ
        LDX 1
        RET

; format: erase every file-system sector, then write an empty table
fs_format:
        STI fs_s, 16
        DO
            CALL fs_erase
            INCM fs_s
            EQI SEC_END
        WHILEZ
        ; fall into fs_qformat

; quick format (the data sectors are blank): new table with /bin
fs_qformat:
        CLR                     ; generations and slots start again:
        PSH                     ; forget the loaded program
        LDY lo(OS_LOADED+1)
        LDX hi(OS_LOADED)
        SCM
        STI fs_t, 0
        CALL fs_taberase
        STI fs_t, 1
        CALL fs_taberase
        STI fs_tab, 0
        STI fs_gen, 0
        STI fs_slot, 0
        CALL fs_ent
        LDX 'G'
        WRE 0
        LDX 'P'
        WRE 1
        LDX 'F'
        WRE 2
        LDX 'S'
        WRE 3
        CLR
        WRE 4
        STI fs_ok, 1
        STI fs_rep, 0
        STI fs_nign, 0
        STI fs_free, 1
        STI fs_lastid, 0
        STI fs_cwd, 0
        CALL fs_newid           ; /bin
        STI fs_epar, 0
        STI fs_etype, T_DIR
        STI fs_efirst, $FF
        STI fs_name, 'b'
        STI fs_name+1, 'i'
        STI fs_name+2, 'n'
        STI fs_i, 3
        DO
            CLR
            PUTAT fs_name
            INCM fs_i
            EQI NAME_MAX+1
        WHILEZ
        J fs_newent

; ============================================================================
; Results for the caller
; ============================================================================

; fill the caller's 17-byte info buffer at K_N for target fs_tid
; (entry at fs_ahi/alo unless fs_tid = 0 = root)
fs_info:
        LD fs_tid
        IFZ
            STI fs_name, '/'
            STI fs_name+1, 0
            STI fs_sz, 0
            STI fs_sz+1, 0
            STI fs_sz+2, 0
            STI fs_v, T_DIR
        ELSE
            CALL fs_getname
            RDE EN_TYPE
            ST fs_v
            RDE EN_FIRST
            ST fs_s
            CALL fs_size        ; a directory's first is $FF: size 0
        ENDIF
        MOVM K_T0, K_N
        STI fs_i, 0
        DO
            LD fs_i
            ADDI fs_name
            RDX
            USTX
            INCM fs_i
            EQI NAME_MAX+1
        WHILEZ
        LD fs_sz
        USTX
        LD fs_sz+1
        USTX
        LD fs_sz+2
        USTX
        LD fs_v
        USTX
        RET

; append fs_v to the caller's string at K_T0 if fs_j+1 < K_B (room for the
; NUL), else set fs_ovf
fs_cput:
        LD fs_j
        INC
        PSH
        LD K_B
        POPY
        XCH                     ; X = j+1, Y = size (SEL is 0 here)
        LTU
        IFZ
            STI fs_ovf, 1
            RET
        ENDIF
        LD fs_v
        USTX
        INCM fs_j
        RET
