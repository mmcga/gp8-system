; ============================================================================
; kernel.inc - GP8K minimal kernel: application binary interface (ABI)
;
;
; Include this file FIRST in every application:
;
;         .include "kernel.inc"         (assemble with -I kernel)
;         .org APP_START
;   main: KPRINTLN "hello"
;         KEXIT 0
;
; Programs run in user mode and reach the kernel only with SYS: KCALL name
; makes the call (it is SYS n, where n is the call's slot divided by 8, plus
; $40 for the OS's calls), and the macros below use it.  The kernel itself
; includes this file too, after defining GP8K_KERNEL; there KCALL is a CALL
; to the slot.  spec/kernel.md describes the interface in full.
; ============================================================================
        .once

K_VERSION   = $21               ; BCD: 2.1
K_BANK      = 63                ; RAM bank owned by the kernel core
FS_BANK     = 62                ; RAM bank owned by the file system
SH_BANK     = 61                ; RAM bank owned by the shell
FS2_BANK    = 60                ; RAM bank owned by the file system (handles)
CON_BANK    = 57                ; console state and line editor
SCR_BANK    = 58                ; console screen copy: banks 58 (rows 0-3)
                                ;   and 59 (rows 4-7)
VIEW_BANK   = 56                ; file viewer state, line-editor history
OSX_BANK    = 255               ; shell scripts (extended RAM)
APP_BANKS   = 56                ; applications may use banks 0 and 2..55
OS_START    = $1000             ; resident services, shell and tools
APP_START   = $6000             ; application area: page 0, $6000-$FFFF
APP_END     = $FFFF
RAW_PAGE    = 7                 ; data-flash page for raw k_fread/k_fwrite

; ---- ABI cells: common RAM $70-$7F (visible in every bank) ---------------
K_A         = $70               ; byte argument / result
K_B         = $71               ; second byte argument (flash page, max len)
K_P         = $72               ; 16-bit pointer argument (little-endian)
K_N         = $74               ; 16-bit number argument (little-endian)
K_SAVBANK   = $76               ; kernel private: caller's BANK
K_CON       = $77               ; kernel private: 1 while the OS runs
K_RET       = $78               ; kernel private, reserved
K_RUN       = $79               ; kernel private: 1 while an app is running
K_MAGIC     = $7A               ; kernel private: $A5,$5A once initialised
K_EXITCODE  = $7C               ; exit code of the last application
K_T0        = $7D               ; kernel private scratch
K_T1        = $7E               ; kernel private scratch
K_LAST      = $7F               ; last byte printed through a system call

        .reserve $70, 16        ; keep the assembler's .var/.cvar away

; ---- system call entry points (fixed forever: $0010 + 8*n) ---------------
k_exit      = $0010             ; end the app; code in K_A; never returns
k_putc      = $0018             ; output K_A
k_getc      = $0020             ; X, K_A <- next input byte (waits)
k_kbhit     = $0028             ; X, K_A <- 1 if an input byte is waiting
k_puts      = $0030             ; print NUL-terminated page-0 string at K_P
k_putsi     = $0038             ; print the NUL-terminated string after CALL
k_puthex    = $0040             ; print K_A as two hex digits
k_putdec    = $0048             ; print K_A as unsigned decimal
k_putdec16  = $0050             ; print K_N as unsigned decimal (K_N kept)
k_readln    = $0058             ; line editor -> RAM[K_P..]; max K_B chars
                                ;   (-> X = length, K_B = CR)
k_fread     = $0060             ; X, K_A <- FLASH[page K_B : K_P]
                                ;   (page > 7: X = 0, K_B <- $FF)
k_fwrite    = $0068             ; program K_A at page K_B (= 7) : K_P
k_ferase    = $0070             ; erase 4 KiB sector at page K_B (= 7) : K_P
k_version   = $0078             ; X, K_A <- K_VERSION; K_P <- name string
K_NSYSCALLS = 14
k_sethook   = $0008             ; K_P = a routine to run on every tick that
                                ;   interrupts the program; 0 = none.
                                ;   SYS 1 only: there is no slot ($0008 is
                                ;   the tick's vector)

; ---- operating-system entry points (system area, $1000) -------------------
OS_MAGIC    = $1000             ; "GPOS" when the system area is installed
OS_BOOT     = $1004             ; JP: mount the file system, start the shell
OS_RETURN   = $100A             ; JP: an application ended: back to the shell
OS_CONPUT   = $10F0             ; JP: console output (kernel internal)
OS_HELP     = $11C8             ; the monitor's help text, NUL-terminated
OS_LOADED   = $10F8             ; code RAM, 2 bytes: table generation and
                                ;   slot of the program k_exec loaded
                                ;   (kernel internal; flash: $FF = none)

; ---- file-system and process calls ($1010 + 8*n) ---------------------------
; All return an error code in X and K_A (E_OK = 0) unless noted.
; Paths are NUL-terminated strings in the caller's RAM (current bank).
f_open      = $1010             ; K_P=path, K_A=mode (0 read, 1 write;
                                ;   others: E_INVAL) -> K_B = handle 0-3
f_close     = $1018             ; K_A=handle
f_getc      = $1020             ; K_A=handle -> X=K_A=byte, K_B=status
                                ;   (0, E_EOF or an error)
f_putc      = $1028             ; K_A=handle, K_B=byte
f_gets      = $1030             ; K_A=handle, K_P=buffer, K_B=max chars
                                ;   -> X=K_A=length, K_B=status (E_EOF
                                ;   only when nothing was read); a line
                                ;   ends at LF, CR is dropped, the rest of
                                ;   a too-long line is skipped (then
                                ;   K_N = 1, else 0); NUL added
f_delete    = $1038             ; K_P=path (file, or empty directory)
f_rename    = $1040             ; K_P=old path, K_N=new path (rename/move)
f_mkdir     = $1048             ; K_P=path
f_readdir   = $1050             ; K_P=directory, K_A=cursor (0 = first),
                                ;   K_N=17-byte info buffer
                                ;   -> K_B = next cursor; E_EOF at the end
f_stat      = $1058             ; K_P=path, K_N=17-byte info buffer
f_chdir     = $1060             ; K_P=path
f_getcwd    = $1068             ; K_P=buffer, K_B=size
f_free      = $1070             ; -> K_N = free 4 KiB sectors,
                                ;    K_B = free file-table entries
k_getargs   = $1078             ; K_P=buffer, K_B=size -> X=K_A=length
k_exec      = $1080             ; K_P=program path, K_N=argument string
                                ;   (0 = none).  Does not return on success.
f_puts      = $1088             ; K_A=handle, K_P=NUL-terminated RAM string
f_seek      = $1090             ; K_A=handle (reading), K_N:K_B = position
                                ;   (24 bit: K_N low 16, K_B high 8);
                                ;   beyond the end: at the end
k_edline    = $1098             ; edit a line on the current screen row:
                                ;   K_P=buffer, K_B=max chars (<= 47),
                                ;   K_A=flags: bit 0 = no new line at the
                                ;   end, bit 1 = start with the text in
                                ;   the buffer -> X = K_A = length,
                                ;   K_B = key that ended it (CR or ESC)
k_script    = $10A0             ; K_P = path of a script: the shell runs
                                ;   its lines, one before each prompt
k_uptime    = $10A8             ; time since the cold boot -> X = K_A =
                                ;   hundredths (0-99), K_N = seconds bits
                                ;   0-15, K_P = seconds bits 16-31
f_read      = $10B0             ; K_A=handle, K_P=buffer, K_B=max (1-255)
                                ;   -> X=K_A=bytes read, K_B=status (E_EOF
                                ;   only when nothing was read)
f_write     = $10B8             ; K_A=handle, K_P=buffer, K_B=count
                                ;   -> X=K_A=status, K_B=bytes written
F_NSYSCALLS = 22

; ---- the kernel's tick (interrupt vector $0008, every TICK_MS) -------------
; Cells in bank OSX_BANK (255), the kernel's.  The tick handler updates
; them; programs read the time with k_uptime.  K_HOOK: the program's tick
; routine, set with k_sethook (spec/kernel.md §3.5); high byte 0 = none.
; The kernel clears it when the program ends or k_exec replaces it.
TICK_MS     = 10                ; tick period the kernel programs (ms)
K_TICKS     = $F8               ; hundredths of a second, 0-99
K_SECS      = $F9               ; seconds since the cold boot, 32 bit LE
K_HOOK      = $FD               ; application tick routine, 16 bit LE

; info buffer filled by f_readdir / f_stat (17 bytes)
FI_NAME     = 0                 ; name, NUL-terminated (max 12 chars)
FI_SIZE     = 13                ; size in bytes, 24-bit little-endian
FI_TYPE     = 16                ; T_FILE or T_DIR
FI_LEN      = 17
T_FILE      = 1
T_DIR       = 2
NAME_MAX    = 12                ; characters in a file name
PATH_MAX    = 39                ; characters in a path

; error codes
E_OK        = 0
E_EOF       = 1                 ; end of file / no more entries
E_NOENT     = 2                 ; no such file or directory
E_EXIST     = 3                 ; already exists
E_NOTDIR    = 4                 ; not a directory
E_ISDIR     = 5                 ; is a directory
E_NOTEMPTY  = 6                 ; directory not empty
E_NOSPC     = 7                 ; flash or file table full
E_NAME      = 8                 ; bad name, or path too long
E_BADF      = 9                 ; bad file handle
E_BUSY      = 10                ; file is open / directory in use
E_INVAL     = 11                ; invalid (e.g. move a directory into itself)
E_MFILE     = 12                ; too many open files (4)
E_NOFS      = 13                ; no file system (format it)
E_NOEXEC    = 14                ; not an executable / does not fit
E_RANGE     = 15                ; buffer too small or outside the caller's
                                ;   RAM (it would overlap $70-$7F or a
                                ;   kernel bank)
E_IO        = 16                ; corrupted data (a broken sector chain)

; ---- keyboard codes (text input mode of the panels) ------------------------
KEY_UP      = $11
KEY_DOWN    = $12
KEY_LEFT    = $13
KEY_RIGHT   = $14
KEY_PGUP    = $15
KEY_PGDN    = $16
KEY_HOME    = $17
KEY_END     = $18
KEY_DEL     = $7F               ; delete the character at the cursor
; Backspace = BS ($08), Enter = CR ($0D), Esc = ESC ($1B), Tab = TAB ($09)

; ---- screen -------------------------------------------------------------------
SCR_ROWS    = 8                 ; 128x64 LCD: 32 x 8 characters
SCR_COLS    = 32
; ---- system calls --------------------------------------------------------
.macro KCALL entry              ; call the kernel: SYS n, or in the kernel CALL
    .ifdef GP8K_KERNEL
        CALL \entry
    .else
        .if ((\entry) & $EF07) || (((\entry) & $1000) && ((\entry) < f_open))
            .error "KCALL: not a system call"
        .endif
        SYS (((\entry) & $1000) >> 6) | (((\entry) & $FF8) >> 3)
    .endif
.endm

; ---- convenience macros for applications ----------------------------------
; All of them clobber A and B unless stated; SEL and BANK are preserved.

.macro KPUTC                    ; output X
        ST K_A
        KCALL k_putc
.endm

.macro KPUTI c                  ; output a constant byte
        STI K_A, \c
        KCALL k_putc
.endm

.macro KNEWLINE
        KPUTI LF
.endm

.macro KGETC                    ; X <- next input byte (waits)
        KCALL k_getc
.endm

.macro KPRINT str               ; print an inline string
        KCALL k_putsi
        .asciz \str
.endm

.macro KPRINTLN str             ; print an inline string and LF
        KCALL k_putsi
        .ascii \str
        .db LF, 0
.endm

.macro KPUTHEX                  ; print X as two hex digits
        ST K_A
        KCALL k_puthex
.endm

.macro KPUTDEC                  ; print X as unsigned decimal
        ST K_A
        KCALL k_putdec
.endm

.macro KREADLN buf, max         ; read a line into RAM[buf]; X <- length
        STI K_P, \buf           ; buf must have room for max+1 bytes
        STI K_B, \max
        KCALL k_readln
.endm

.macro KEXIT code=0             ; terminate the application
        STI K_A, \code
        KCALL k_exit
.endm

.macro KOPEN path, mode         ; open RAM path; X = error, K_B = handle
        STI K_P, \path
        STI K_A, \mode
        KCALL f_open
.endm
