/* run_tests.c - GP-8 test runner.
 *
 * The suite has five parts:
 *   - golden output: assemble the sources under tests/golden and compare the
 *     .bin, .lst, .hex, standard output, standard error and exit status with
 *     the files recorded by the current build;
 *   - disassembler round trip: assemble, disassemble, reassemble, and require
 *     the same bytes (from both the raw image and the Intel HEX file);
 *   - simulator: assemble the programs under tests/sim, run them, and compare
 *     the final state, display output and exit status with the recorded output;
 *   - kernel: compare bin/kernel.bin with its golden, boot it and enter the
 *     monitor;
 *   - kernel programs: run the programs under tests/kernel on the kernel, with
 *     typed input, and compare as for the simulator;
 *   - flash images: build images with gp8fs, compare the build output and the
 *     file system's listing and checksum, boot them, and read back what the
 *     kernel wrote;
 *   - proved code: the machine code the Lean proofs are about (lean/Gp8) is
 *     the code in bin/kernel.bin, at the address the kernel's listing gives.
 *
 * Run from the repository root; "make test" does. The tools are driven as
 * separate processes, so the suite needs only a C compiler.
 *
 * Text goldens are stored with LF line endings and compared after turning
 * CR LF into LF: the assembler and simulator write text products in text
 * mode, so their bytes depend on the host.
 *
 *     run_tests [--record]
 *
 * --record writes the current output as the new golden files. Use it only
 * when a behavior change is intended; the ground rule is that no output
 * changes.
 */
#include <errno.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "opcodes.h"

#ifdef _WIN32
#include <direct.h>
#define MKDIR(path) _mkdir(path)
#else
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#define MKDIR(path) mkdir(path, 0777)
#endif

#define GOLDEN_DIR "tests/golden"
#define SIM_DIR    "tests/sim"
#define KERNEL_DIR "tests/kernel"
#define IMAGE_DIR  "tests/image"
#define TMP_DIR    "tests/tmp"
#define KERNEL_BIN "bin/kernel.bin"
#define PATHLEN    1024
#define CMDBUF     8192

/* cmd.exe splits an unqualified relative command at '/', so name the tools
 * with backslashes there. Arguments may keep forward slashes. */
#ifdef _WIN32
#define ASM_BASE ".\\bin\\gp8asm"
#define DIS_BASE ".\\bin\\gp8dis"
#define SIM_BASE ".\\bin\\gp8"
#define FS_BASE  ".\\bin\\gp8fs"
#define LEAN_BASE ".\\bin\\gp8lean"
#else
#define ASM_BASE "bin/gp8asm"
#define DIS_BASE "bin/gp8dis"
#define SIM_BASE "bin/gp8"
#define FS_BASE  "bin/gp8fs"
#define LEAN_BASE "bin/gp8lean"
#endif

typedef struct {
    const char *name;       /* golden file stem */
    const char *source;     /* source stem under GOLDEN_DIR */
    const char *args;       /* extra gp8asm arguments */
    bool roundtrip;         /* disassemble and reassemble the products */
} AsmCase;

typedef struct {
    const char *name;       /* program and golden file stem */
    const char *args;       /* extra gp8 simulator arguments */
} SimCase;

typedef struct {
    const char *name;       /* golden file stem under IMAGE_DIR */
    const char *args;       /* gp8fs image arguments */
    const char *boot;       /* gp8 arguments to boot the image, or NULL */
    const char *readback;   /* after booting, "FSPATH=FILE": the file the
                               kernel wrote must hold FILE's bytes;
                               "FSPATH=@PATH": those of the image's file
                               PATH as gp8fs built it */
    const char *poke;       /* "OFFSET=BYTE ...": damage the image before
                               booting it (gp8fs poke), or NULL */
} ImageCase;

static const AsmCase asm_cases[] = {
    {"basics",        "basics",        "",                                true},
    {"empty",         "empty",         "",                                true},
    {"macros",        "macros",        "",                                true},
    {"structs",       "structs",       "",                                true},
    {"funcs",         "funcs",         "",                                true},
    {"funcs_nostrip", "funcs",         "--no-strip",                      false},
    {"ram",           "ram",           "",                                true},
    {"segs",          "segs",          "",                                true},
    {"include",       "include",       "",                                true},
    {"incdir",        "incdir",        "-I tests/golden/support/include", true},
    {"prelude",       "prelude",       "",                                true},
    {"flags",         "flags",         "-D FOO=42",                       true},
    {"quirks",        "quirks",        "",                                true},
    {"warnings",      "warnings",      "",                                false},
    {"errors",        "errors",        "",                                false},
    {"skip",          "skip",          "",                                false},
    {"skip_ok",       "skip_ok",       "",                                true},
    {"noprelude",     "noprelude",     "--no-prelude",                    true},
    {"full",          "full",          "--full",                          false},
};

static const SimCase sim_cases[] = {
    {"arith",   ""},
    {"display", "--show-output"},
    {"input",   "--text \"A\""},
    {"trace",   "--trace"},
    {"fault",   ""},
    {"wait",    ""},
    {"user",    "--show-output"},
    {"kstack",  ""},
    {"call",    ""},
    {"busy",    "--random-ram --max 1000"},
};

/* Programs run on the kernel: each source under KERNEL_DIR includes
 * bin/kernel.bin and puts a program in the application area; the arguments
 * type the input that starts and drives it. */
static const SimCase kernel_cases[] = {
    {"readln_kb",   "--type \"mon\\rr\\rab\\r\""},
    {"readln_bank", "--type \"mon\\rr\\rab\\r\""},
    {"load_err",    "--type \"mon\\rl\\r:30000000D1000\\ri\\r\" --show-output"},
    {"hook_sel",    "--type \"mon\\rr\\r\" --max 5000000"},
    {"putsi_x",     "--type \"mon\\rr\\r\""},
    {"noos",        "--type \"mon\\re 1000\\ro\\rr\\r\" --max 30000000"},
    {"mon_oscall",  "--type \"mon\\rr\\r\" --max 30000000"},
    {"load_wrap",   "--type \"mon\\rl\\r:020000040001F9\\r"
                    ":10FFF8004142434445464748494A4B4C4D4E4F5071\\r:00000001FF\\r"
                    "d 10000\\rd 20000\\r\" --max 100000000"},
};

/* Inputs named img_* are made in TMP_DIR by make_image_inputs(). */
#define T TMP_DIR "/"
#define BOOT " --max 30000000 --type "
/* The system's programs in /bin, for the cases that run them */
#define SYS "--system "
static const ImageCase image_cases[] = {
    {"empty", "", BOOT "\"ls\\r\"", NULL, NULL},
    {"files",
     SYS "--file /notes=" T "img_notes.txt --file /r=" T "img_ff.bin --file /e=" T "img_empty.txt"
     " --file /data/ff=" T "img_ff.bin --file /data/mixed=" T "img_mixed.bin"
     " --file /data/a=" T "img_3580.bin --file /data/b=" T "img_3581.bin"
     " --file /r=" T "img_notes.txt",
     BOOT "\"cat /notes\\rcat /r\\rls /data\\rcp /data/mixed /m2\\r\"",
     "/m2=" T "img_mixed.bin", NULL},
    {"programs", "--file /bin/hello=" IMAGE_DIR "/hello.asm",
     BOOT "\"ls /bin\\rhello\\r\"", NULL, NULL},
    /* a program that fills the application area, 0x6000-0xFFFF */
    {"huge", "--file /bin/huge=" IMAGE_DIR "/huge.asm", BOOT "\"huge\\r\"", NULL, NULL},
    /* programs run in user mode: a fault ends the program, the OS reports
       it, and the shell carries on: a write to a private ABI cell, a call
       into the kernel's code, a SYS with no such call, a stack overflow */
    {"faults_a", "--file /bin/w=" IMAGE_DIR "/fault_w.asm --file /bin/j=" IMAGE_DIR "/fault_j.asm",
     BOOT "\"w\\rj\\r\"", NULL, NULL},
    {"faults_b", "--file /bin/s=" IMAGE_DIR "/fault_s.asm --file /bin/p=" IMAGE_DIR "/fault_p.asm",
     BOOT "\"s\\rp\\rls\\r\"", NULL, NULL},
    /* f_read and f_write: blocks, the end of the file, rejected buffers
       and handles, and a file written in one block */
    {"block", "--file /n=" T "img_notes.txt --file /bin/bk=" IMAGE_DIR "/block.asm",
     BOOT "\"bk\\rcat /w\\r\"", NULL, NULL},
    /* a tick hook set with k_sethook, which makes system calls itself */
    {"hook", "--file /bin/hook=" IMAGE_DIR "/hook.asm", BOOT "\"hook\\r\"", NULL, NULL},
    {"app", "--app " IMAGE_DIR "/hello.asm", BOOT "\"mon\\rr\\r\"", NULL, NULL},
    {"full", SYS "--file /filler=" T "img_sysfiller.bin", BOOT "\"cp /filler /x\\rls\\r\"", NULL, NULL},
    {"over", "--file /over=" T "img_over.bin", NULL, NULL, NULL},
    {"badname", "--file /abcdefghijklm=" T "img_notes.txt", NULL, NULL, NULL},
    /* a name byte below '!' (here a space), as the kernel refuses it */
    {"badchar", "--file \"/a b=" T "img_notes.txt\"", NULL, NULL, NULL},
    {"outside", "--file /bin/low=" IMAGE_DIR "/low.asm", NULL, NULL, NULL},
    /* A program cannot have a system call write into or read from a kernel
       bank by selecting it: k_readln into the shell's bank 61, and f_write
       from the kernel's bank 63, are refused (the kernel before this took
       both) */
    {"bank61", "--file /bin/b61=" IMAGE_DIR "/bank61.asm", BOOT "\"b61\\rXYZ\\r\"", NULL, NULL},
    {"readbank", "--file /bin/rb=" IMAGE_DIR "/readbank.asm", BOOT "\"rb\\rls\\r\"", NULL, NULL},
    /* A write that finds the disk full leaves the file as it was: replacing
       /n keeps its old contents, and a new /m is not left behind (the
       kernel before this emptied /n at f_close, and `write` then deleted
       it) */
    {"replace_full", SYS "--file /n=" T "img_notes.txt --file /filler=" T "img_fill80.bin",
     BOOT "\"write /n\\rZZ\\r.\\rls\\r\"", "/n=" T "img_notes.txt", NULL},
    {"new_full", SYS "--file /n=" T "img_notes.txt --file /filler=" T "img_fill80.bin",
     BOOT "\"write /m\\rZZ\\r.\\rls\\r\"", NULL, NULL},
    /* #4: when `write f` fails on a full disk, the shell deletes f, not the
       file named by what the typed line left where the name was; with any
       text, no partial file is left */
    {"write_full", SYS "--file /filler=" T "img_sysfiller.bin",
     BOOT "\"write f\\rxxxxxx/filler\\rwrite g\\rhello world\\rls\\r\"", NULL, NULL},
    /* #6: a line ended by LF reports K_B = CR */
    {"lineend", "--file /bin/le=" IMAGE_DIR "/lineend.asm",
     BOOT "\"le\\rab\\ncd\\nef\\r\"", NULL, NULL},
    /* #10: lines ended by CR LF arrive one each, with K_B = CR, and the
       shell after the program sees no empty line */
    {"crlf", "--file /bin/le=" IMAGE_DIR "/lineend.asm",
     BOOT "\"le\\rab\\r\\ncd\\r\\nef\\r\\nls\\r\\n\"", NULL, NULL},
    /* #7: a script line over 47 characters stops the script; it does not
       run cut short */
    {"script_long",
     "--file /autoexec=" T "img_longline.txt --file /docs/letters/june.txt=" T "img_notes.txt"
     " --file /backup/letters/may.txt=" T "img_notes.txt",
     BOOT "\"ls /backup/letters\\r\"", NULL, NULL},
    /* #9: RESET while cp writes /dst, just after the first sector is
       finalized and a second one linked, before its first byte: the 3603rd
       flash byte programmed. /dst then ends in an empty sector, and f_gets
       must still return its last line (no LF) with K_B = E_OK */
    /* k_script: a program starts a script, which the shell then runs */
    {"script", "--file /s=" T "img_script.txt --file /bin/sc=" IMAGE_DIR "/script.asm",
     BOOT "\"sc\\r\"", NULL, NULL},
    /* A key typed while a script's last line runs is kept when the script
       ends: the first key ("l") arrives 100000 cycles in, during the
       /autoexec line "ls /bin", and the shell then runs "ls" */
    {"script_keys", "--file /autoexec=" T "img_autoexec.txt",
     " --max 30000000 --type-delay 100000 --type \"ls\\r\"", NULL, NULL},
    /* A script runs past 255 lines: line 256 ("ls") runs (the count is
       16 bits; at 65535 lines the shell says "script too long") */
    {"script_256", "--file /autoexec=" T "img_256lines.txt",
     " --max 300000000", NULL, NULL},
    /* A full file table (/bin and its 10 files, /autoexec and the 115
       files the script makes): new entries get "no space", and a refused rename keeps the
       file; after a delete, the next new entry compacts the table */
    {"table_full", SYS "--file /autoexec=" T "img_fill.txt",
     " --max 400000000 --type-delay 1000000000"
     " --type \"df\\rtouch x\\rmv t1 u1\\rmkdir d\\r\"", NULL, NULL},
    {"table_compact", SYS "--file /autoexec=" T "img_fill.txt",
     " --max 400000000 --type-delay 1000000000"
     " --type \"rm t2\\rtouch x\\rdf\\rmv t1 u1\\r\"", NULL, NULL},
    /* RESET during that compaction (flash writes 1957-4005): early in the
       copy, late in it, and while the new entry for x is written. Every
       file that existed survives, t2 stays deleted, and x appears only
       when its entry was complete (a sweep of 49 points agreed) */
    {"compact_reset_a", SYS "--file /autoexec=" T "img_fill.txt",
     " --max 400000000 --type-delay 1000000000 --reset-after-writes 2456"
     " --type \"rm t2\\rtouch x\\rdf\\r\"", NULL, NULL},
    {"compact_reset_b", SYS "--file /autoexec=" T "img_fill.txt",
     " --max 400000000 --type-delay 1000000000 --reset-after-writes 3756"
     " --type \"rm t2\\rtouch x\\rdf\\r\"", NULL, NULL},
    {"compact_reset_c", SYS "--file /autoexec=" T "img_fill.txt",
     " --max 400000000 --type-delay 1000000000 --reset-after-writes 4000"
     " --type \"rm t2\\rtouch x\\rdf\\r\"", NULL, NULL},
    {"fgets_reset",
     SYS "--file /src=" T "img_crossing.txt --file /bin/fg=" IMAGE_DIR "/fgets.asm",
     " --max 100000000 --type-delay 1000000000 --reset-after-writes 3603"
     " --type \"cp /src /dst\\rfg\\r\"", NULL, NULL},
    /* f_getc and f_gets report bad handles in K_B */
    {"handles", "--file /bin/hd=" IMAGE_DIR "/handles.asm", BOOT "\"hd\\r\"", NULL, NULL},
    /* Every system call that returns keeps BANK and SEL and returns with
       PAGE 0 */
    {"calls", "--file /bin/ca=" IMAGE_DIR "/calls.asm", BOOT "\"ca\\rxab\\rcd\\r\"", NULL, NULL},
    /* k_exec refuses a program whose sector chain is broken: its first
       sector (18, at 0x12000) links to a free sector, or to itself */
    {"exec_badlink", "--file /bin/big=" IMAGE_DIR "/big.asm",
     BOOT "\"big\\r\"", NULL, "12001=30"},
    {"exec_loop", "--file /bin/big=" IMAGE_DIR "/big.asm",
     BOOT "\"big\\r\"", NULL, "12001=12"},
    /* A k_exec refused after the checks of its sectors (a byte of big's
       second sector, 19, changed: E_IO) leaves the caller's common RAM
       $00-$03 as it was (the kernel before this kept exec's variables
       there) */
    {"exec_keep", "--file /bin/big=" IMAGE_DIR "/big.asm --file /bin/ek=" IMAGE_DIR "/exec_keep.asm",
     BOOT "\"ek\\r\"", NULL, "13210=55"},
    /* A file whose first sector (18) links to itself: reading stops with
       E_IO (cp says "corrupted file" and keeps what it read), and rm
       still deletes it. (The system's files go after /f, so /f keeps its
       sector) */
    {"chain_loop", "--file /f=" T "img_3581.bin --file /g=" T "img_notes.txt " SYS,
     BOOT "\"cp /f /h\\rrm /f\\rls\\r\"", NULL, "12001=12"},
    /* /b's sector (20) linked into /a's second one (19): mounting names b
       as damaged, and while it is, rm /b erases nothing (df stays put).
       Mounted again after rm (mon, o), the file system has no damage, and
       the first write erases b's sector: /a is whole throughout */
    {"cross_link_a", "--file /a=" T "img_3581.bin --file /b=" T "img_notes.txt " SYS,
     BOOT "\"df\\rrm /b\\rdf\\r\"", NULL, "14001=13"},
    {"cross_link_b", "--file /a=" T "img_3581.bin --file /b=" T "img_notes.txt " SYS,
     BOOT "\"rm /b\\rmon\\ro\\rmkdir /d\\rdf\\rls\\r\"", "/a=" T "img_3581.bin", "14001=13"},
    /* The table's header overwritten: no file system. Every file command
       fails with "no file system" and the shell carries on */
    {"nofs", "--file /a=" T "img_notes.txt", BOOT "\"ls\\rcat /a\\rmkdir /d\\rcd /\\rls\\r\"",
     NULL, "10000=00"},
    /* Checksums: a byte changed in /a (sector 18) and in /bin/hello (19).
       cat and cp say "corrupted file" (cp keeps nothing: the bad sector
       is refused whole), and the program does not run */
    {"checksum", "--file /a=" T "img_notes.txt --file /bin/hello=" IMAGE_DIR "/hello.asm " SYS,
     BOOT "\"cat /a\\rcp /a /b\\rhello\\r\"", NULL, "12205=51 13210=00"},
    /* A count past the sector's 3580 bytes is capped at 3580: in /a's
       unsealed sector (18) reading stops at the sector's end, and /c's
       sealed sector (19) fails its checksum */
    {"bigcount", "--file /a=" T "img_notes.txt --file /c=" T "img_notes.txt " SYS,
     BOOT "\"cp /a /b\\rcp /c /d\\rls\\r\"", NULL, "12003=0F 121C6=00 13003=0F"},
    /* A sector without the seal (as in an image from before checksums) is
       not checked: the changed byte is read as it is */
    {"unsealed", "--file /a=" T "img_notes.txt " SYS,
     BOOT "\"cat /a\\r\"", NULL, "12205=51 121C6=00"},
    /* /b's directory (id $77) does not exist: mounting names b as lost */
    {"lost", "--file /a=" T "img_3581.bin --file /b=" T "img_notes.txt " SYS,
     BOOT "\"ls\\r\"", NULL, "10062=77"},
    /* Directories /a and /a/b made each other's parent: unreachable from
       the root, they do not stop the file system from working */
    {"dir_loop", "--file /a/b/x=" T "img_notes.txt",
     BOOT "\"ls\\rmkdir /c\\rls\\r\"", NULL, "10042=03"},
    /* A parent chain that loops, from cwd: four pairs of entries with one
       id each (f1-f8) fill the list of superseded entries, so /z, made a
       directory with the id of /a and the parent /a/b, is not ignored, and /a's parent
       is /a/b. The prompt's f_getcwd stops after 255 parents with E_RANGE
       ("?"), as pwd does, and mv into /a/b stops with E_INVAL (the kernel
       before this filled the kernel stack, and looped) */
    {"parent_loop",
     "--file /f1=" T "img_empty.txt --file /f2=" T "img_empty.txt --file /f3=" T "img_empty.txt"
     " --file /f4=" T "img_empty.txt --file /f5=" T "img_empty.txt --file /f6=" T "img_empty.txt"
     " --file /f7=" T "img_empty.txt --file /f8=" T "img_empty.txt --file /z=" T "img_empty.txt"
     " --file /a/b/x=" T "img_empty.txt --file /d/y=" T "img_empty.txt " SYS,
     BOOT "\"cd /a/b\\rpwd\\rmv /d /a/b\\r\"", NULL,
     "10061=02 100A1=04 100E1=06 10121=08 10141=0B 10142=0C 10143=02"},
    /* k_exec reuses the code RAM for the program it loaded last; the
       monitor makes it load the file again */
    {"exec_cache", "--file /bin/cnt=" IMAGE_DIR "/count.asm",
     BOOT "\"cnt\\rcnt\\r\"", NULL, NULL},
    {"exec_cache_mon", "--file /bin/cnt=" IMAGE_DIR "/count.asm",
     BOOT "\"cnt\\rcnt\\rmon\\ro\\rcnt\\r\"", NULL, NULL},
    /* Names of 12 characters and paths of 39 work; 13 and 41 are refused
       ("bad name") */
    {"paths", SYS,
     BOOT "\"mkdir /abcdefghijkl\\rmkdir /abcdefghijklm\\rmkdir /abcdefghijkl/abcdefghijkl\\r"
     "mkdir /abcdefghijkl/abcdefghijkl/abcdefghijkl\\r"
     "touch /abcdefghijkl/abcdefghijkl/abcdefghijkl/x\\r\"", NULL, NULL},
    /* Relative names go deeper than a 39-character path: the prompt's
       f_getcwd (40-byte buffer) then says E_RANGE and the prompt shows
       "?"; pwd (48 bytes) still prints the 41-character path, and the
       rest works */
    {"deep", "",
     BOOT "\"mkdir /abcdefghijkl\\rcd /abcdefghijkl\\rmkdir abcdefghijkl\\rcd abcdefghijkl\\r"
     "mkdir abcdefghijkl\\rcd abcdefghijkl\\rmkdir q\\rcd q\\rpwd\\rcd ..\\rls\\r\"", NULL, NULL},
    /* Empty files and directories: an empty program is not executable, an
       empty directory lists nothing, rmdir refuses a non-empty one and rm
       any directory; f_gets on an empty file gives 00 01 at once */
    {"empties", SYS "--file /e=" T "img_empty.txt --file /bin/z=" T "img_empty.txt",
     BOOT "\"cp /e /f\\rz\\rmkdir d\\rls d\\rrmdir /bin\\rrm d\\r\"", NULL, NULL},
    {"fgets_empty", "--file /dst=" T "img_empty.txt --file /bin/fg=" IMAGE_DIR "/fgets.asm",
     BOOT "\"fg\\r\"", NULL, NULL},
    /* The monitor checks its arguments: too many digits, page 8, the
       protected core, below the application area, page 1 for r, no
       address, an unknown command; dumps stop at the end of the flash */
    {"mon_args_a", "", BOOT "\"mon\\rd 123456\\rd 80000\\re 0\\r\"", NULL, NULL},
    {"mon_args_b", "", BOOT "\"mon\\re\\rr 5fff\\rr 1b000\\r\"", NULL, NULL},
    {"mon_args_c", "", BOOT "\"mon\\rx\\rd 7fffc\\r\"", NULL, NULL},
    /* A dump stops at the end of page 7 within a row too (the kernel before
       this went on with page 0's first bytes) */
    {"mon_dump_end", "", BOOT "\"mon\\rd 7fffe\\r\"", NULL, NULL},
    /* The loader takes a type 04 record only with its 2 data bytes: one
       with none is "bad page" (the kernel before this took the page from
       the record before it, here a type 05 record holding 00 07, and the
       data then went to page 7) */
    {"load_page_len", "",
     BOOT "\"mon\\rl\\r:020000050007F2\\r:00000004FC\\r:02000000AABB99\\r:00000001FF\\r"
     "d 70000\\r\"", NULL, NULL},
    /* The monitor's help text is the OS's; without the OS, h says so */
    {"mon_help", "", BOOT "\"mon\\rh\\r\"", NULL, NULL},
    {"mon_help_noos", "", BOOT "\"mon\\re 1000\\rh\\r\"", NULL, NULL},
    /* cat and ls show a control byte, and $7F-$FF, as the viewer does:
       '.', TAB a space, CR nothing; so a file's bytes, or a name from a
       host-built image (dx, its x made 0C, FF), cannot move the cursor, clear
       the screen or define a glyph (the shell before this sent them to
       the console as they were) */
    {"ctrl", "--file /c=" T "img_ctrl.txt --file /dx=" T "img_notes.txt",
     BOOT "\"cat /c\\rls\\r\"", NULL, "10069=0C"},
    /* The shell's help is /bin/help.txt, shown as cat shows a file */
    {"help", SYS, BOOT "\"help\\r\"", NULL, NULL},
    {"help_missing", "", BOOT "\"help\\r\"", NULL, NULL},
    /* The native assembler (asm) and the host assembler produce the same
       executable from the syntax they share */
    {"native_asm",
     SYS "--file /src/t.s=" IMAGE_DIR "/native.s --file /h=" T "img_native.asm",
     " --max 200000000 --type \"asm /src/t.s /t\\rls\\r\"", "/t=@/h", NULL},
    /* the native assembler's CALL to the kernel is SYS n, and PRINT SYS 7 */
    {"native_call", SYS "--file /c.s=" IMAGE_DIR "/native_call.s",
     " --max 200000000 --type \"asm /c.s /bin/c\\rc\\r\"", NULL, NULL},
    /* Writing an existing file replaces it only when it is closed: write
       gives /n new contents, and a RESET at any of the 27 flash writes
       leaves either the old contents or the new ones, never a partial
       file (a sweep agreed; the kernel before this emptied /n at writes
       17-20 and left part of the new text at 21-22) */
    {"overwrite", SYS "--file /n=" T "img_notes.txt",
     BOOT "\"write /n\\rZZ\\r.\\r\"", "/n=" T "img_zz.txt", NULL},
    {"overwrite_reset_a", SYS "--file /n=" T "img_notes.txt",
     " --max 30000000 --reset-after-writes 17 --type \"write /n\\rZZ\\r.\\r\"",
     "/n=" T "img_notes.txt", NULL},
    {"overwrite_reset_b", SYS "--file /n=" T "img_notes.txt",
     " --max 30000000 --reset-after-writes 21 --type \"write /n\\rZZ\\r.\\r\"",
     "/n=" T "img_notes.txt", NULL},
    {"overwrite_reset_c", SYS "--file /n=" T "img_notes.txt",
     " --max 30000000 --reset-after-writes 27 --type \"write /n\\rZZ\\r.\\r\"",
     "/n=" T "img_zz.txt", NULL},
    /* The text editor saves through /.edit.tmp: an edit is saved whole; on
       a full disk the save fails and the file keeps its old text; a RESET
       while the copy is written leaves the old file (and a partial copy),
       and one after the old file is deleted leaves the new text in
       /.edit.tmp (a sweep of all 79 flash writes of a save agreed) */
    {"edit_save", SYS "--file /n=" T "img_notes.txt",
     BOOT "\"edit /n\\rZZ\\x1bs\\x1bq\\r\"", "/n=" T "img_notes_zz.txt", NULL},
    {"edit_full", SYS "--file /n=" T "img_notes.txt --file /filler=" T "img_fill80.bin",
     BOOT "\"edit /n\\rZZ\\x1bs\\x1bq\\x1bq\\r\"", "/n=" T "img_notes.txt", NULL},
    {"edit_reset_a", SYS "--file /n=" T "img_notes.txt",
     " --max 30000000 --reset-after-writes 30 --type \"edit /n\\rZZ\\x1bs\"", NULL, NULL},
    {"edit_reset_b", SYS "--file /n=" T "img_notes.txt",
     " --max 30000000 --reset-after-writes 63 --type \"edit /n\\rZZ\\x1bs\"",
     "/.edit.tmp=" T "img_notes_zz.txt", NULL},
    /* k_fwrite and k_ferase return E_RANGE for a page other than 7, and
       k_fwrite E_IO for a byte that does not read back */
    {"rawflash", "--file /bin/rf=" IMAGE_DIR "/rawflash.asm", BOOT "\"rf\\r\"", NULL, NULL},
    /* k_uptime and k_edline return with PAGE 0 */
    {"page", "--file /bin/pg=" IMAGE_DIR "/page.asm", BOOT "\"pg\\rab\\r\"", NULL, NULL},
    /* k_edline restores the program's cursor setting */
    {"cursor", "--file /bin/cu=" IMAGE_DIR "/cursor.asm",
     BOOT "\"cu\\rab\\r\" --show-output", NULL, NULL},
    {"write", SYS "", BOOT "\"write w\\rGP-8 notes\\rfirst line\\rsecond line\\r.\\rls\\r\"",
     "/w=" T "img_notes.txt", NULL},
};
#undef T
#undef BOOT

static int checks, failures;
static bool recording;
static const char *asm_exe, *dis_exe, *sim_exe, *fs_exe;
static char exe_buf[5][PATHLEN];

static void die(const char *fmt, ...)
{
    va_list ap;
    fputs("run_tests: ", stderr);
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fputc('\n', stderr);
    exit(2);
}

static void fail(const char *fmt, ...)
{
    va_list ap;
    failures++;
    fputs("FAIL: ", stdout);
    va_start(ap, fmt);
    vprintf(fmt, ap);
    va_end(ap);
    fputc('\n', stdout);
}

static void *xmalloc(size_t n)
{
    void *p = malloc(n ? n : 1);
    if (!p)
        die("out of memory");
    return p;
}

static void *xrealloc(void *p, size_t n)
{
    p = realloc(p, n ? n : 1);
    if (!p)
        die("out of memory");
    return p;
}

static bool file_exists(const char *path)
{
    FILE *f = fopen(path, "rb");
    if (!f)
        return false;
    fclose(f);
    return true;
}

/* The whole file, or NULL if it cannot be read. Always NUL-terminated. */
static char *read_all(const char *path, size_t *len)
{
    FILE *f = fopen(path, "rb");
    if (!f)
        return NULL;
    size_t cap = 4096, n = 0;
    char *buf = xmalloc(cap + 1);
    for (;;) {
        n += fread(buf + n, 1, cap - n, f);
        if (n < cap)
            break;
        cap *= 2;
        buf = xrealloc(buf, cap + 1);
    }
    bool bad = ferror(f) != 0;
    fclose(f);
    if (bad) {
        free(buf);
        return NULL;
    }
    buf[n] = 0;
    *len = n;
    return buf;
}

static bool write_all(const char *path, const char *data, size_t len)
{
    FILE *f = fopen(path, "wb");
    if (!f)
        return false;
    bool ok = fwrite(data, 1, len, f) == len;
    return fclose(f) == 0 && ok;
}

static void copy_file(const char *from, const char *to)
{
    size_t n;
    char *data = read_all(from, &n);
    if (!data)
        die("cannot read %s", from);
    if (!write_all(to, data, n))
        die("cannot write %s", to);
    free(data);
}

/* CR LF -> LF, in place. */
static void normalize_text(char *s, size_t *len)
{
    size_t j = 0;
    for (size_t i = 0; i < *len; i++) {
        if (s[i] == '\r' && i + 1 < *len && s[i + 1] == '\n')
            continue;
        s[j++] = s[i];
    }
    s[j] = 0;
    *len = j;
}

static void snippet(const char *p, char *out, size_t cap)
{
    size_t n = 0;
    while (p[n] && p[n] != '\n' && n + 1 < cap) {
        out[n] = p[n];
        n++;
    }
    out[n] = 0;
}

static void compare_file(const char *label, const char *expected_path,
                         const char *actual_path, bool text)
{
    checks++;
    bool have_expected = file_exists(expected_path);
    bool have_actual = file_exists(actual_path);
    if (!have_expected && !have_actual)
        return;
    if (have_expected != have_actual) {
        fail("%s: %s should %s, but %s", label, expected_path,
             have_expected ? "exist" : "not exist",
             have_actual ? "it does" : "it does not");
        return;
    }
    size_t ne, na;
    char *e = read_all(expected_path, &ne);
    char *a = read_all(actual_path, &na);
    if (!e || !a)
        die("cannot read %s or %s", expected_path, actual_path);
    if (text) {
        normalize_text(e, &ne);
        normalize_text(a, &na);
    }
    if (ne != na || memcmp(e, a, ne != 0 ? ne : 1) != 0) {
        if (text) {
            size_t i = 0, line = 1;
            while (i < ne && i < na && e[i] == a[i]) {
                if (e[i] == '\n')
                    line++;
                i++;
            }
            char es[161], as[161];
            snippet(e + (i < ne ? i : ne), es, sizeof es);
            snippet(a + (i < na ? i : na), as, sizeof as);
            fail("%s: text differs at line %zu (expected %zu bytes, got %zu)\n"
                 "  expected: %s\n  actual:   %s",
                 label, line, ne, na, es, as);
        } else {
            size_t i = 0;
            while (i < ne && i < na && e[i] == a[i])
                i++;
            fail("%s: bytes differ at offset 0x%zX (expected %zu bytes, got %zu)",
                 label, i, ne, na);
        }
    }
    free(e);
    free(a);
}

static void record_file(const char *actual_path, const char *expected_path, bool text)
{
    if (!file_exists(actual_path)) {
        remove(expected_path);
        return;
    }
    if (!text) {
        copy_file(actual_path, expected_path);
        return;
    }
    size_t n;
    char *s = read_all(actual_path, &n);
    if (!s)
        die("cannot read %s", actual_path);
    normalize_text(s, &n);
    if (!write_all(expected_path, s, n))
        die("cannot write %s", expected_path);
    free(s);
}

/* In --record mode this stores the output; otherwise it compares it. */
static void check_file(const char *label, const char *actual_path,
                       const char *expected_path, bool text)
{
    if (recording) {
        checks++;
        record_file(actual_path, expected_path, text);
    } else {
        compare_file(label, expected_path, actual_path, text);
    }
}

/* system() returns the program's status on Windows and a wait status on
 * POSIX. */
static int status_code(int rc)
{
#ifdef _WIN32
    return rc;
#else
    if (rc == -1)
        return -1;
    if (WIFEXITED(rc))
        return WEXITSTATUS(rc);
    return 128 + WTERMSIG(rc);
#endif
}

static int run_cmd(const char *what, const char *cmd, const char *out_path,
                   const char *err_path)
{
    char full[CMDBUF + 2 * PATHLEN + 32];
    snprintf(full, sizeof full, "%s > %s 2> %s", cmd, out_path, err_path);
    int rc = system(full);
    if (rc == -1) {
        fail("%s: could not start the command", what);
        return -1;
    }
    return status_code(rc);
}

static void write_exit(const char *path, int status)
{
    char buf[32];
    int n = snprintf(buf, sizeof buf, "%d\n", status);
    if (!write_all(path, buf, (size_t)n))
        die("cannot write %s", path);
}

/* Assemble source into bin/lst/hex. lst or hex may be NULL when only the
 * binary is wanted. */
static int assemble(const char *what, const char *source, const char *bin,
                    const char *lst, const char *hex, const char *extra,
                    const char *out_path, const char *err_path)
{
    char cmd[CMDBUF];
    if (lst && hex)
        snprintf(cmd, sizeof cmd,
                 "%s %s -o %s -l %s --hex %s %s",
                 asm_exe, source, bin, lst, hex, extra);
    else
        snprintf(cmd, sizeof cmd, "%s %s -o %s %s", asm_exe, source, bin, extra);
    return run_cmd(what, cmd, out_path, err_path);
}

static const char *resolve_exe(const char *base, int slot)
{
    if (file_exists(base))
        return base;
    snprintf(exe_buf[slot], sizeof exe_buf[slot], "%s.exe", base);
    return file_exists(exe_buf[slot]) ? exe_buf[slot] : NULL;
}

static void roundtrip(const char *name, const char *bin)
{
    char dis[PATHLEN], re[PATHLEN], out[PATHLEN], err[PATHLEN];
    char cmd[CMDBUF], label[PATHLEN];
    int st;

    snprintf(dis, sizeof dis, TMP_DIR "/rt_%s.dis.asm", name);
    snprintf(re, sizeof re, TMP_DIR "/rt_%s.re.bin", name);
    snprintf(out, sizeof out, TMP_DIR "/rt_%s.out", name);
    snprintf(err, sizeof err, TMP_DIR "/rt_%s.err", name);

    snprintf(cmd, sizeof cmd, "%s %s -o %s", dis_exe, bin, dis);
    st = run_cmd("disassemble (binary)", cmd, out, err);
    if (st != 0) {
        fail("%s: disassembler failed on the binary (status %d)", name, st);
        return;
    }
    st = assemble("reassemble (binary)", dis, re, NULL, NULL, "--no-prelude",
                  out, err);
    if (st != 0) {
        fail("%s: reassembling the disassembly failed (status %d)", name, st);
        return;
    }
    snprintf(label, sizeof label, "%s: disassembler round trip (binary)", name);
    compare_file(label, bin, re, false);
}

static void roundtrip_hex(const char *name, const char *bin)
{
    char hex[PATHLEN], dis[PATHLEN], re[PATHLEN], out[PATHLEN], err[PATHLEN];
    char cmd[CMDBUF], label[PATHLEN];
    int st;

    snprintf(hex, sizeof hex, TMP_DIR "/%s.hex", name);
    snprintf(dis, sizeof dis, TMP_DIR "/rt_%s.hex.dis.asm", name);
    snprintf(re, sizeof re, TMP_DIR "/rt_%s.hex.re.bin", name);
    snprintf(out, sizeof out, TMP_DIR "/rt_%s.hex.out", name);
    snprintf(err, sizeof err, TMP_DIR "/rt_%s.hex.err", name);
    if (!file_exists(hex)) {
        fail("%s: no HEX file to disassemble", name);
        return;
    }
    snprintf(cmd, sizeof cmd, "%s %s -o %s", dis_exe, hex, dis);
    st = run_cmd("disassemble (HEX)", cmd, out, err);
    if (st != 0) {
        fail("%s: disassembler failed on the HEX file (status %d)", name, st);
        return;
    }
    st = assemble("reassemble (HEX)", dis, re, NULL, NULL, "--no-prelude",
                  out, err);
    if (st != 0) {
        fail("%s: reassembling the HEX disassembly failed (status %d)", name, st);
        return;
    }
    snprintf(label, sizeof label, "%s: disassembler round trip (HEX)", name);
    compare_file(label, bin, re, false);
}

static void run_asm_case(const AsmCase *c)
{
    char src[PATHLEN], bin[PATHLEN], lst[PATHLEN], hex[PATHLEN];
    char out[PATHLEN], err[PATHLEN], exitf[PATHLEN];
    char gbin[PATHLEN], glst[PATHLEN], ghex[PATHLEN];
    char gout[PATHLEN], gerr[PATHLEN], gexit[PATHLEN];
    int before = failures, st;

    snprintf(src, sizeof src, GOLDEN_DIR "/%s.asm", c->source);
    snprintf(bin, sizeof bin, TMP_DIR "/%s.bin", c->name);
    snprintf(lst, sizeof lst, TMP_DIR "/%s.lst", c->name);
    snprintf(hex, sizeof hex, TMP_DIR "/%s.hex", c->name);
    snprintf(out, sizeof out, TMP_DIR "/%s.stdout", c->name);
    snprintf(err, sizeof err, TMP_DIR "/%s.stderr", c->name);
    snprintf(exitf, sizeof exitf, TMP_DIR "/%s.exit", c->name);
    snprintf(gbin, sizeof gbin, GOLDEN_DIR "/%s.bin", c->name);
    snprintf(glst, sizeof glst, GOLDEN_DIR "/%s.lst", c->name);
    snprintf(ghex, sizeof ghex, GOLDEN_DIR "/%s.hex", c->name);
    snprintf(gout, sizeof gout, GOLDEN_DIR "/%s.stdout", c->name);
    snprintf(gerr, sizeof gerr, GOLDEN_DIR "/%s.stderr", c->name);
    snprintf(gexit, sizeof gexit, GOLDEN_DIR "/%s.exit", c->name);

    remove(bin);
    remove(lst);
    remove(hex);
    remove(out);
    remove(err);
    remove(exitf);

    st = assemble(c->name, src, bin, lst, hex, c->args, out, err);
    write_exit(exitf, st);
    if (st < 0)
        return;

    check_file("binary", bin, gbin, false);
    check_file("listing", lst, glst, true);
    check_file("HEX", hex, ghex, true);
    check_file("standard output", out, gout, true);
    check_file("standard error", err, gerr, true);
    check_file("exit status", exitf, gexit, true);

    if (!recording && st == 0 && c->roundtrip) {
        roundtrip(c->name, bin);
        roundtrip_hex(c->name, bin);
    }
    printf("%s %s\n", failures == before ? "PASS" : "FAIL", c->name);
}

static void run_sim_case(const SimCase *c)
{
    char src[PATHLEN], bin[PATHLEN], out[PATHLEN], err[PATHLEN], exitf[PATHLEN];
    char cmd[CMDBUF];
    int before = failures, st;

    snprintf(src, sizeof src, SIM_DIR "/%s.asm", c->name);
    snprintf(bin, sizeof bin, TMP_DIR "/sim_%s.bin", c->name);
    snprintf(out, sizeof out, TMP_DIR "/sim_%s.stdout", c->name);
    snprintf(err, sizeof err, TMP_DIR "/sim_%s.stderr", c->name);
    snprintf(exitf, sizeof exitf, TMP_DIR "/sim_%s.exit", c->name);

    remove(bin);
    remove(out);
    remove(err);
    st = assemble("assemble simulator program", src, bin, NULL, NULL,
                  "--no-prelude", out, err);
    if (st != 0) {
        fail("%s: could not assemble the simulator program (status %d)",
             c->name, st);
        return;
    }
    snprintf(cmd, sizeof cmd, "%s %s %s", sim_exe, bin, c->args);
    st = run_cmd(c->name, cmd, out, err);
    write_exit(exitf, st);
    if (st < 0)
        return;

    snprintf(src, sizeof src, SIM_DIR "/%s.stdout", c->name);
    check_file("simulator output", out, src, true);
    snprintf(src, sizeof src, SIM_DIR "/%s.stderr", c->name);
    check_file("simulator error", err, src, true);
    snprintf(src, sizeof src, SIM_DIR "/%s.exit", c->name);
    check_file("simulator exit status", exitf, src, true);
    printf("%s %s (simulator)\n", failures == before ? "PASS" : "FAIL", c->name);
}

/* A program on the kernel (kernel_cases): assemble it with the kernel's
 * include file and image, run it with the typed input, and compare the
 * display, final state and exit status with the recorded files. */
static void run_kernel_case(const SimCase *c)
{
    char src[PATHLEN], bin[PATHLEN], out[PATHLEN], err[PATHLEN], exitf[PATHLEN];
    char cmd[CMDBUF];
    int before = failures, st;

    snprintf(src, sizeof src, KERNEL_DIR "/%s.asm", c->name);
    snprintf(bin, sizeof bin, TMP_DIR "/kernel_%s.bin", c->name);
    snprintf(out, sizeof out, TMP_DIR "/kernel_%s.stdout", c->name);
    snprintf(err, sizeof err, TMP_DIR "/kernel_%s.stderr", c->name);
    snprintf(exitf, sizeof exitf, TMP_DIR "/kernel_%s.exit", c->name);

    remove(bin);
    remove(out);
    remove(err);
    st = assemble("assemble kernel program", src, bin, NULL, NULL,
                  "-I kernel -I .", out, err);
    if (st != 0) {
        fail("%s: could not assemble the kernel program (status %d)", c->name, st);
        return;
    }
    snprintf(cmd, sizeof cmd, "%s %s %s", sim_exe, bin, c->args);
    st = run_cmd(c->name, cmd, out, err);
    write_exit(exitf, st);
    if (st < 0)
        return;

    snprintf(src, sizeof src, KERNEL_DIR "/%s.stdout", c->name);
    check_file("kernel program output", out, src, true);
    snprintf(src, sizeof src, KERNEL_DIR "/%s.stderr", c->name);
    check_file("kernel program error", err, src, true);
    snprintf(src, sizeof src, KERNEL_DIR "/%s.exit", c->name);
    check_file("kernel program exit status", exitf, src, true);
    printf("%s %s (kernel program)\n", failures == before ? "PASS" : "FAIL", c->name);
}

/* The kernel: the Makefile builds bin/kernel.bin; this test pins the image
 * with a golden file and checks that it boots and enters the monitor. */
static void run_kernel_test(void)
{
    char out[PATHLEN], err[PATHLEN], exitf[PATHLEN], cmd[CMDBUF];
    int before = failures, st;

    snprintf(out, sizeof out, TMP_DIR "/kernel.stdout");
    snprintf(err, sizeof err, TMP_DIR "/kernel.stderr");
    snprintf(exitf, sizeof exitf, TMP_DIR "/kernel.exit");
    remove(out);
    remove(err);
    remove(exitf);

    if (!file_exists(KERNEL_BIN)) {
        fail("kernel: %s is missing (run make kernel)", KERNEL_BIN);
        return;
    }
    check_file("kernel image", KERNEL_BIN, GOLDEN_DIR "/kernel.bin", false);

    snprintf(cmd, sizeof cmd,
             "%s %s --type \"mon\\ri\\r\" --max 5000000",
             sim_exe, KERNEL_BIN);
    st = run_cmd("kernel boot", cmd, out, err);
    write_exit(exitf, st);
    if (st < 0)
        return;
    check_file("kernel boot output", out, GOLDEN_DIR "/kernel.stdout", true);
    check_file("kernel boot error", err, GOLDEN_DIR "/kernel.stderr", true);
    check_file("kernel boot exit status", exitf, GOLDEN_DIR "/kernel.exit", true);
    printf("%s kernel (boot + monitor)\n", failures == before ? "PASS" : "FAIL");
}

/* The data files the image cases put on disk, made here so that their
 * bytes do not depend on how the checkout stores text. */
static void make_image_inputs(void)
{
    static const struct {
        const char *name;
        size_t len;
        int kind;           /* 0 text, 1 0xFF, 2 mixed, 3 pattern, 4 'x',
                               5 lines, 6 len empty lines then text,
                               7 len lines: text and a number,
                               8 a copy of the file text */
        const char *text;   /* kind 0 */
    } inputs[] = {
        {"img_notes.txt", 0, 0, "GP-8 notes\nfirst line\nsecond line\n"},
        {"img_empty.txt", 0, 4, NULL}, {"img_ff.bin", 5000, 1, NULL},
        {"img_mixed.bin", 9000, 2, NULL}, {"img_3580.bin", 3580, 3, NULL},
        {"img_3581.bin", 3581, 3, NULL},
        {"img_sysfiller.bin", 335800 - 13 * 3580, 4, NULL},
        {"img_over.bin", 336521, 4, NULL},
        /* #7: the first line is 53 characters; cut at 47 it would copy to
           /backup/letters/ju */
        {"img_longline.txt", 0, 0,
         "cp -f /docs/letters/june.txt /backup/letters/june.txt\nls /backup\n"},
        /* #9: 87 lines of 40 digits, then a last line with no LF that
           crosses the end of the first sector (3580 bytes) */
        {"img_crossing.txt", 87 * 41 + 20, 5, "the last line, no LF"},
        {"img_script.txt", 0, 0, "ls /bin\nls\n"},
        {"img_autoexec.txt", 0, 0, "ls /bin\n"},
        {"img_256lines.txt", 255, 6, "ls\n"},
        {"img_fill.txt", 115, 7, "touch t"},
        {"img_notes_zz.txt", 0, 0, "ZZGP-8 notes\nfirst line\nsecond line\n"},
        {"img_zz.txt", 0, 0, "ZZ\n"},
        /* control bytes: ESC Y 1 5, CR, BS, TAB, a glyph defined (ESC D
           $80 and 8 rows), $80 and $7F */
        {"img_ctrl.txt", 0, 0,
         "ok\x1b" "Y\x01\x05" "X\rY\bZ\tT\x1b" "D\x80\x0f\x0f\x0f\x0f\x0f\x0f\x0f\x0f"
         "\x80\x7f\n"},
        {"img_fill80.bin", 80 * 3580, 4, NULL},
        {"img_native.asm", 0, 8, IMAGE_DIR "/native.s"},  /* for gp8fs */
    };
    for (size_t i = 0; i < sizeof inputs / sizeof inputs[0]; i++) {
        const char *text = inputs[i].text;
        size_t len = inputs[i].kind == 0 ? strlen(text)
                     : inputs[i].kind == 6 ? inputs[i].len + strlen(text) : inputs[i].len;
        char *data = xmalloc(len + 1), path[PATHLEN];
        uint32_t x = 8;
        for (size_t k = 0; k < len; k++) {
            x = x * 1103515245u + 12345u;
            switch (inputs[i].kind) {
            case 0: data[k] = text[k]; break;
            case 1: data[k] = (char)0xFF; break;
            case 2: data[k] = (char)((x >> 16) % 4 == 0 ? 0xFF : (x >> 8) & 0xFF); break;
            case 3: data[k] = (char)(k * 7 + 3); break;
            case 6:
                data[k] = k < inputs[i].len ? '\n' : text[k - inputs[i].len];
                break;
            case 5:
                data[k] = k >= 87 * 41 ? text[k - 87 * 41]
                          : k % 41 == 40 ? '\n' : (char)('0' + k % 41 % 10);
                break;
            default: data[k] = 'x'; break;
            }
        }
        if (inputs[i].kind == 8) {      /* a copy of a fixture */
            size_t n;
            free(data);
            data = read_all(text, &n);
            if (!data)
                die("cannot read %s", text);
            len = n;
        }
        if (inputs[i].kind == 7) {      /* len lines: text, then 1, 2, ... */
            free(data);
            data = xmalloc(inputs[i].len * (strlen(text) + 8) + 1);
            len = 0;
            for (size_t k = 1; k <= inputs[i].len; k++)
                len += (size_t)sprintf(data + len, "%s%u\n", text, (unsigned)k);
        }
        snprintf(path, sizeof path, TMP_DIR "/%s", inputs[i].name);
        if (!write_all(path, data, len))
            die("cannot write %s", path);
        free(data);
    }
}

/* Run a command with standard output and error into log, then add a line
 * with its exit status. */
static int run_log(const char *what, const char *cmd, const char *log)
{
    char full[CMDBUF + PATHLEN + 32];
    snprintf(full, sizeof full, "%s > %s 2>&1", cmd, log);
    int rc = system(full);
    if (rc == -1) {
        fail("%s: could not start the command", what);
        return -1;
    }
    int st = status_code(rc);
    FILE *f = fopen(log, "ab");
    if (!f)
        die("cannot write %s", log);
    fprintf(f, "exit %d\n", st);
    fclose(f);
    return st;
}

/* The listing of an image's file system, and an FNV-1a checksum of the
 * file-system area (flash pages 1-6), into path. A listing that fails (an
 * image with no file system) is recorded like any other, with its exit
 * status. */
static bool list_image(const char *what, const char *image, const char *path)
{
    char cmd[CMDBUF], chk[PATHLEN + 8];
    snprintf(cmd, sizeof cmd, "%s tree %s", fs_exe, image);
    run_log(what, cmd, path);
    /* then gp8fs check: what it finds, checksums the kernel wrote included */
    snprintf(cmd, sizeof cmd, "%s check %s", fs_exe, image);
    snprintf(chk, sizeof chk, "%s.chk", path);
    run_log(what, cmd, chk);
    size_t cn;
    char *report = read_all(chk, &cn);
    FILE *g = fopen(path, "ab");
    if (!report || !g)
        die("cannot append %s to %s", chk, path);
    fwrite(report, 1, cn, g);
    fclose(g);
    free(report);
    size_t n;
    char *flash = read_all(image, &n);
    if (!flash || n != 0x80000)
        die("%s is not a 512KiB image", image);
    uint32_t h = 2166136261u;
    for (size_t i = 0x10000; i < 0x70000; i++)
        h = (h ^ (uint8_t)flash[i]) * 16777619u;
    free(flash);
    FILE *f = fopen(path, "ab");
    if (!f)
        die("cannot write %s", path);
    fprintf(f, "file system checksum %08lX\n", (unsigned long)h);
    fclose(f);
    return true;
}

/* A flash image (image_cases): build it, list it, boot it, list it again. */
static void run_image_case(const ImageCase *c)
{
    char img[PATHLEN], after[PATHLEN], log[PATHLEN], golden[PATHLEN], cmd[CMDBUF];
    int before = failures, st;

    snprintf(img, sizeof img, TMP_DIR "/image_%s.bin", c->name);
    snprintf(after, sizeof after, TMP_DIR "/image_%s.after.bin", c->name);
    remove(img);
    remove(after);

    snprintf(log, sizeof log, TMP_DIR "/image_%s.build", c->name);
    snprintf(cmd, sizeof cmd, "%s image -o %s %s", fs_exe, img, c->args);
    st = run_log(c->name, cmd, log);
    snprintf(golden, sizeof golden, IMAGE_DIR "/%s.build", c->name);
    check_file("image build", log, golden, true);

    if (st == 0 && c->poke) {
        char out[PATHLEN], err[PATHLEN];
        snprintf(out, sizeof out, TMP_DIR "/image_%s.poke.out", c->name);
        snprintf(err, sizeof err, TMP_DIR "/image_%s.poke.err", c->name);
        snprintf(cmd, sizeof cmd, "%s poke %s %s", fs_exe, img, c->poke);
        if (run_cmd(c->name, cmd, out, err) != 0)
            fail("%s: gp8fs poke failed", c->name);
    }

    if (st == 0) {
        snprintf(log, sizeof log, TMP_DIR "/image_%s.tree", c->name);
        snprintf(golden, sizeof golden, IMAGE_DIR "/%s.tree", c->name);
        if (list_image(c->name, img, log))
            check_file("image listing", log, golden, true);
    }
    if (st == 0 && c->boot) {
        snprintf(log, sizeof log, TMP_DIR "/image_%s.boot", c->name);
        snprintf(cmd, sizeof cmd, "%s %s --save-flash %s%s", sim_exe, img, after, c->boot);
        run_log(c->name, cmd, log);
        snprintf(golden, sizeof golden, IMAGE_DIR "/%s.boot", c->name);
        check_file("image boot", log, golden, true);

        snprintf(log, sizeof log, TMP_DIR "/image_%s.after", c->name);
        snprintf(golden, sizeof golden, IMAGE_DIR "/%s.after", c->name);
        if (list_image(c->name, after, log))
            check_file("image listing after boot", log, golden, true);
    }
    if (st == 0 && c->boot && c->readback) {
        char fspath[PATHLEN], out[PATHLEN], err[PATHLEN], label[2 * PATHLEN + 32];
        const char *eq = strchr(c->readback, '=');
        snprintf(fspath, sizeof fspath, "%.*s", (int)(eq - c->readback), c->readback);
        snprintf(out, sizeof out, TMP_DIR "/image_%s.readback", c->name);
        snprintf(err, sizeof err, TMP_DIR "/image_%s.readback.err", c->name);
        snprintf(cmd, sizeof cmd, "%s cat %s %s", fs_exe, after, fspath);
        if (run_cmd(c->name, cmd, out, err) != 0) {
            fail("%s: gp8fs cat %s failed", c->name, fspath);
        } else if (eq[1] == '@') {
            /* "FSPATH=@OTHER": compare with the file OTHER as the image
               was built (gp8fs put it there) */
            char want[PATHLEN];
            snprintf(want, sizeof want, TMP_DIR "/image_%s.want", c->name);
            snprintf(cmd, sizeof cmd, "%s cat %s %s", fs_exe, img, eq + 2);
            if (run_cmd(c->name, cmd, want, err) != 0) {
                fail("%s: gp8fs cat %s failed", c->name, eq + 2);
            } else {
                snprintf(label, sizeof label, "%s: %s, the same as %s", c->name, fspath,
                         eq + 2);
                compare_file(label, want, out, false);
            }
        } else {
            snprintf(label, sizeof label, "%s: %s as the kernel wrote it", c->name, fspath);
            compare_file(label, eq + 1, out, false);
        }
    }
    printf("%s %s (flash image)\n", failures == before ? "PASS" : "FAIL", c->name);
}

/* ---- proved code -------------------------------------------------------- */

static const struct {
    const char *name;
    int code;
    int length;
} opcode_names[] = {
#define OPNAME(code, mnemonic, length) {#mnemonic, code, length},
    GP8_OPCODES(OPNAME)
#undef OPNAME
};

/* The length of the instruction with opcode `code`, or 0 if none. */
static int opcode_length(int code)
{
    for (size_t i = 0; i < sizeof opcode_names / sizeof opcode_names[0]; i++)
        if (opcode_names[i].code == code)
            return opcode_names[i].length;
    return 0;
}

/* The value of a Lean `Op.xxx.byte`, or -1. */
static int lean_opcode(const char *name, size_t len)
{
    for (size_t i = 0; i < sizeof opcode_names / sizeof opcode_names[0]; i++) {
        const char *m = opcode_names[i].name;
        size_t k = 0;
        while (k < len && m[k] && (m[k] | 0x20) == name[k])
            k++;
        if (k == len && !m[k])
            return opcode_names[i].code;
    }
    return -1;
}

/* The proofs about the kernel's own machine code (lean/Gp8/Chkbuf.lean,
 * Entry.lean, Tick.lean) hold a copy of its bytes and its address: they must be the
 * kernel's as it was built. `file` defines `<name>Addr` and `<name>Code`,
 * and `sym` is the routine's label in bin/kernel.lst. The copy must also
 * end where its docstring says: in whole instructions, the last of them
 * `last_op` at `last_at`, so a copy cut short, or one that runs on, fails. */
static void run_proof_code_check(const char *file, const char *name, const char *sym_name,
                                 unsigned long last_at, const char *last_op)
{
    char lean_path[PATHLEN], addr_def[64], code_def[64], sym_key[64];
    snprintf(lean_path, sizeof lean_path, "lean/Gp8/%s", file);
    snprintf(addr_def, sizeof addr_def, "def %sAddr : Word := 0x", name);
    snprintf(code_def, sizeof code_def, "def %sCode : List Byte :=", name);
    snprintf(sym_key, sizeof sym_key, "  %s ", sym_name);
    size_t nl, nk, nst;
    char *lean = read_all(lean_path, &nl);
    char *kern = read_all(KERNEL_BIN, &nk);
    char *lst = read_all("bin/kernel.lst", &nst);
    int before = failures;
    checks++;
    if (!lean || !kern || !lst)
        die("cannot read %s, %s or bin/kernel.lst", lean_path, KERNEL_BIN);
    const char *a = strstr(lean, addr_def);
    const char *c = strstr(lean, code_def);
    const char *sym = strstr(lst, sym_key);
    if (!a || !c || !sym)
        die("%s or bin/kernel.lst: %sAddr, %sCode or %s not found", lean_path, name, name,
            sym_name);
    unsigned long addr = strtoul(a + strlen(addr_def), NULL, 16);
    const char *dollar = strchr(sym, '$');
    unsigned long at = dollar ? strtoul(dollar + 1, NULL, 16) : 0;
    if (at != addr)
        fail("proved code: %sAddr is 0x%04lX but %s is at 0x%04lX", name, addr, sym_name, at);
    const char *p = strchr(c, '[');
    const char *end = p ? strchr(p, ']') : NULL;
    size_t n = 0;
    if (p)
        p++;
    while (p && p < end) {                  /* items: Op.xxx.byte or 0xNN */
        while (p < end && strchr(" \t\r\n,", *p))
            p++;
        if (p >= end)
            break;
        int v;
        if (!strncmp(p, "Op.", 3)) {
            const char *q = p + 3, *dot = strchr(q, '.');
            v = dot ? lean_opcode(q, (size_t)(dot - q)) : -1;
        } else {
            v = (int)strtol(p, NULL, 16);
        }
        if (v < 0 || addr + n >= nk || (uint8_t)kern[addr + n] != v) {
            fail("proved code: byte %u of %sCode (0x%04lX) is not the kernel's",
                 (unsigned)n, name, addr + n);
            break;
        }
        n++;
        while (p < end && *p != ',')
            p++;
    }
    if (n == 0)
        fail("proved code: %sCode is empty", name);
    if (failures == before) {               /* where the copy ends */
        unsigned long pos = addr, last = addr;
        while (pos < addr + n && pos < nk) {
            int len = opcode_length((uint8_t)kern[pos]);
            if (len == 0)
                break;
            last = pos;
            pos += (unsigned long)len;
        }
        int op = lean_opcode(last_op, strlen(last_op));
        if (pos != addr + n || last != last_at || (uint8_t)kern[last] != op)
            fail("proved code: %sCode ends at 0x%04lX, not with the %s at 0x%04lX", name,
                 addr + n - 1, last_op, last_at);
    }
    printf("%s %s (the code lean/Gp8/%s proves, %u bytes)\n",
           failures == before ? "PASS" : "FAIL", sym_name, file, (unsigned)n);
    free(lean);
    free(kern);
    free(lst);
}

/* ---- the file system's order of writes ----------------------------------- */

/* lean/Gp8/Fs/Trace.lean records, as lines, the flash writes the crash
 * model of the file system makes for these operations, and proves that the
 * model makes them. Here the kernel runs each one with --flash-log, its
 * writes are named the same way (see Trace.lean), and they must be those
 * lines: so the order of writes the crash theorems are about is the
 * kernel's. */
typedef struct {
    const char *name;       /* the case; <name>Lines in Trace.lean */
    const char *files;      /* gp8fs image arguments */
    const char *type;       /* typed at the shell */
} TraceCase;

static const TraceCase trace_cases[] = {
    {"replace", SYS "--file /n=" TMP_DIR "/img_notes.txt", "write /n\\rZZ\\r.\\r"},
    {"create", SYS "--file /n=" TMP_DIR "/img_notes.txt", "write /m\\rAB\\r.\\r"},
    {"big", SYS "--file /n=" TMP_DIR "/img_notes.txt --file /a=" TMP_DIR "/img_3581.bin", "cp /a /m\\r"},
    {"delete", SYS "--file /n=" TMP_DIR "/img_notes.txt", "rm /n\\r"},
    {"rename", SYS "--file /n=" TMP_DIR "/img_notes.txt", "mv /n /m\\r"},
};

#define TRACE_LINES 256
#define TRACE_LEN 48

/* The kernel's flash writes in `log` (P ADDR BYTE, E ADDR), named as the
 * model's writes are. Returns the number of lines, or -1. */
static int fs_trace(const char *log, char out[][TRACE_LEN])
{
    FILE *f = fopen(log, "r");
    if (!f)
        return -1;
    enum { OTHER, BYTES, COUNT } last = OTHER;
    unsigned last_sec = 0, run = 0, lo = 0xFF, hi = 0xFF;
    int n = 0;
    char buf[64];
    while (fgets(buf, sizeof buf, f) && n < TRACE_LINES - 1) {
        char kind;
        unsigned addr, v = 0;
        if (sscanf(buf, "%c %x %x", &kind, &addr, &v) < 2)
            continue;
        if (kind == 'P' && v == 0xFF)
            continue;               /* programs nothing */
        unsigned sec = addr >> 12, off = addr & 0xFFF, slot = off >> 5, b = off & 31;
        bool table = sec == 16 || sec == 17;
        char s[TRACE_LEN];
        if (kind == 'E') {
            if (table)
                snprintf(s, sizeof s, "taberase %u", sec - 16);
            else
                snprintf(s, sizeof s, "erase %u", sec);
        } else if (table && slot == 0) {
            snprintf(s, sizeof s, b < 4 ? "magic %u" : "gen %u", sec - 16);
        } else if (table) {
            static const char *const field[] = {"", "id", "parent", "type"};
            if (b == 0)
                snprintf(s, sizeof s, v == 0x55 ? "live %u" : v == 0 ? "kill %u" : "state %u",
                         slot);
            else if (b < 4)
                snprintf(s, sizeof s, "field %u %s", slot, field[b]);
            else if (b == 4)
                snprintf(s, sizeof s, "field %u first %u", slot, v);
            else if (b >= 8 && b < 20)
                snprintf(s, sizeof s, "field %u name", slot);
            else
                snprintf(s, sizeof s, "slot %u byte %u", slot, b);
        } else if (off == 2 || off == 3) {
            if (last != COUNT || last_sec != sec) {
                lo = hi = 0xFF;
                n++;
            }
            if (off == 2)
                lo = v;
            else
                hi = v;
            snprintf(out[n - 1], TRACE_LEN, "count %u %u", sec, lo | hi << 8);
            last = COUNT;
            last_sec = sec;
            continue;
        } else if (off >= 4 && off != 0x1C4 && off != 0x1C5 && off != 0x1C6) {
            if (last != BYTES || last_sec != sec) {
                run = 0;
                n++;
            }
            snprintf(out[n - 1], TRACE_LEN, "bytes %u %u", sec, ++run);
            last = BYTES;
            last_sec = sec;
            continue;
        } else if (off == 0) {
            snprintf(s, sizeof s, "alloc %u", sec);
        } else if (off == 1) {
            snprintf(s, sizeof s, "link %u %u", sec, v);
        } else {
            snprintf(s, sizeof s, "seal %u", sec);    /* checksum, then the seal byte */
        }
        last = OTHER;
        /* a name's bytes, and a checksum and its seal, are one write each */
        if (n > 0 && !strcmp(out[n - 1], s) && (strstr(s, " name") || !strncmp(s, "seal", 4)))
            continue;
        snprintf(out[n++], TRACE_LEN, "%s", s);
    }
    fclose(f);
    return n;
}

/* The lines of `def <name>Lines : List String := [...]` in Trace.lean. */
static int trace_expected(const char *lean, const char *name, char out[][TRACE_LEN])
{
    char def[64];
    snprintf(def, sizeof def, "def %sLines : List String :=", name);
    const char *p = strstr(lean, def);
    if (!p)
        return -1;
    p += strlen(def);
    int n = 0;
    while (*p && *p != ']' && n < TRACE_LINES) {
        if (*p++ != '"')
            continue;
        const char *q = strchr(p, '"');
        if (!q)
            return -1;
        snprintf(out[n++], TRACE_LEN, "%.*s", (int)(q - p), p);
        p = q + 1;
    }
    return n;
}

static void run_trace_case(const TraceCase *c, const char *lean)
{
    static char got[TRACE_LINES][TRACE_LEN], want[TRACE_LINES][TRACE_LEN];
    char img[PATHLEN], log[PATHLEN], out[PATHLEN], err[PATHLEN], cmd[CMDBUF];
    int before = failures;

    snprintf(img, sizeof img, TMP_DIR "/trace_%s.bin", c->name);
    snprintf(log, sizeof log, TMP_DIR "/trace_%s.flash", c->name);
    snprintf(out, sizeof out, TMP_DIR "/trace_%s.out", c->name);
    snprintf(err, sizeof err, TMP_DIR "/trace_%s.err", c->name);
    remove(log);
    snprintf(cmd, sizeof cmd, "%s image -o %s %s", fs_exe, img, c->files);
    if (run_cmd(c->name, cmd, out, err) != 0) {
        fail("%s: gp8fs image failed", c->name);
    } else {
        snprintf(cmd, sizeof cmd, "%s %s --max 100000000 --flash-log %s --type \"%s\"", sim_exe,
                 img, log, c->type);
        run_cmd(c->name, cmd, out, err);
        int ng = fs_trace(log, got);
        int nw = lean ? trace_expected(lean, c->name, want) : -1;
        checks++;
        if (ng < 0) {
            fail("%s: no flash log %s", c->name, log);
        } else if (nw < 0) {
            fail("%s: %sLines not found in lean/Gp8/Fs/Trace.lean", c->name, c->name);
        } else {
            int i = 0;
            while (i < ng && i < nw && !strcmp(got[i], want[i]))
                i++;
            if (i < ng || i < nw)
                fail("%s: write %d is \"%s\" in the kernel, \"%s\" in Trace.lean (%d and %d "
                     "writes; the kernel's are in %s)", c->name, i + 1, i < ng ? got[i] : "",
                     i < nw ? want[i] : "", ng, nw, log);
        }
    }
    printf("%s %s (the writes lean/Gp8/Fs/Trace.lean models)\n",
           failures == before ? "PASS" : "FAIL", c->name);
}

/* ---- the Lean model against the simulator ------------------------------- */

/* bin/gp8lean (make lean) runs an image on the Lean model and prints the
 * same --trace lines and final state as bin/gp8. Each case runs both with
 * the same arguments and compares what they print, except the display box,
 * which the Lean model does not draw, and line endings. */

/* Copy `in` to `out` without CRs and without the display box's lines. */
static bool trace_filter(const char *in, const char *out)
{
    FILE *f = fopen(in, "rb"), *g = fopen(out, "wb");
    if (!f || !g) {
        if (f) fclose(f);
        if (g) fclose(g);
        return false;
    }
    char line[512];
    while (fgets(line, sizeof line, f)) {
        if (line[0] == '+' || line[0] == '|')
            continue;
        size_t n = strlen(line);
        while (n && (line[n - 1] == '\n' || line[n - 1] == '\r'))
            line[--n] = 0;
        fprintf(g, "%s\n", line);
    }
    fclose(f);
    fclose(g);
    return true;
}

static void lean_case(const char *lean_exe, const char *name, const char *image,
                      const char *args)
{
    char a[PATHLEN], b[PATHLEN], fa[PATHLEN], fb[PATHLEN], err[PATHLEN], cmd[CMDBUF];
    int before = failures;
    snprintf(a, sizeof a, TMP_DIR "/lean_%s.gp8", name);
    snprintf(b, sizeof b, TMP_DIR "/lean_%s.lean", name);
    snprintf(fa, sizeof fa, TMP_DIR "/lean_%s.gp8.txt", name);
    snprintf(fb, sizeof fb, TMP_DIR "/lean_%s.lean.txt", name);
    snprintf(err, sizeof err, TMP_DIR "/lean_%s.err", name);
    snprintf(cmd, sizeof cmd, "%s %s --trace %s", sim_exe, image, args);
    run_cmd(name, cmd, a, err);
    snprintf(cmd, sizeof cmd, "%s %s --trace %s", lean_exe, image, args);
    run_cmd(name, cmd, b, err);
    if (!trace_filter(a, fa) || !trace_filter(b, fb)) {
        fail("%s: no output to compare", name);
    } else {
        char label[PATHLEN];
        snprintf(label, sizeof label, "%s: gp8lean's trace against gp8's", name);
        compare_file(label, fa, fb, false);
    }
    printf("%s %s (the Lean model against the simulator)\n",
           failures == before ? "PASS" : "FAIL", name);
}

/* The simulator cases and the kernel programs, with their own arguments
 * and --trace, and the kernel's boot. */
static void run_lean_cases(void)
{
    const char *lean_exe = resolve_exe(LEAN_BASE, 4);
    if (!lean_exe) {
        printf("SKIP the Lean model against the simulator (bin/gp8lean is not built: "
               "make lean)\n");
        return;
    }
    char image[PATHLEN];
    for (size_t i = 0; i < sizeof sim_cases / sizeof sim_cases[0]; i++) {
        if (strstr(sim_cases[i].args, "--random-ram"))
            continue;                       /* the model's RAM starts zeroed */
        snprintf(image, sizeof image, TMP_DIR "/sim_%s.bin", sim_cases[i].name);
        lean_case(lean_exe, sim_cases[i].name, image, sim_cases[i].args);
    }
    lean_case(lean_exe, "boot", KERNEL_BIN, "--max 20000");
    for (size_t i = 0; i < sizeof kernel_cases / sizeof kernel_cases[0]; i++) {
        snprintf(image, sizeof image, TMP_DIR "/kernel_%s.bin", kernel_cases[i].name);
        lean_case(lean_exe, kernel_cases[i].name, image, kernel_cases[i].args);
    }
}

int main(int argc, char **argv)
{
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--record")) {
            recording = true;
        } else if (!strcmp(argv[i], "-h") || !strcmp(argv[i], "--help")) {
            puts("usage: run_tests [--record]\n"
                 "\n"
                 "  --record   replace the golden files with the current output\n");
            return 0;
        } else {
            die("unknown option %s (try --help)", argv[i]);
        }
    }

    asm_exe = resolve_exe(ASM_BASE, 0);
    dis_exe = resolve_exe(DIS_BASE, 1);
    sim_exe = resolve_exe(SIM_BASE, 2);
    fs_exe = resolve_exe(FS_BASE, 3);
    if (!asm_exe || !dis_exe || !sim_exe || !fs_exe)
        die("the tools are not built; run make first");
    if (MKDIR(TMP_DIR) != 0 && errno != EEXIST)
        die("cannot create %s", TMP_DIR);

    for (size_t i = 0; i < sizeof asm_cases / sizeof asm_cases[0]; i++)
        run_asm_case(&asm_cases[i]);
    for (size_t i = 0; i < sizeof sim_cases / sizeof sim_cases[0]; i++)
        run_sim_case(&sim_cases[i]);
    run_kernel_test();
    for (size_t i = 0; i < sizeof kernel_cases / sizeof kernel_cases[0]; i++)
        run_kernel_case(&kernel_cases[i]);
    /* each to the instruction its docstring names: u_chkbuf's last RET
       (PLL PPC), u_rte's RTE, u_start's RTE, the vector's GTO (JP irq),
       irq's last RTI, and u_fault's GTO to irq_hookret (a prefix of it) */
    run_proof_code_check("Chkbuf.lean", "chkbuf", "u_chkbuf", 0x08B7, "ppc");
    run_proof_code_check("Entry.lean", "entry", "u_entry", 0x00D3, "rte");
    run_proof_code_check("Ustart.lean", "ustart", "u_start", 0x06BA, "rte");
    run_proof_code_check("Tick.lean", "vector", "IRQ_VECTOR", 0x000F, "gto");
    run_proof_code_check("Tick.lean", "irq", "irq", 0x0687, "rti");
    run_proof_code_check("Hook.lean", "ufault", "u_fault", 0x012F, "gto");
    run_proof_code_check("FlashCalls.lean", "fwslot", "k_fwrite", 0x006C, "gto");
    run_proof_code_check("FlashCalls.lean", "fwrite", "sys_fwrite", 0x0958, "ppc");
    run_proof_code_check("FlashCalls.lean", "feslot", "k_ferase", 0x0074, "gto");
    run_proof_code_check("FlashCalls.lean", "ferase", "sys_ferase", 0x098D, "ppc");
    run_proof_code_check("ShortCalls.lean", "frslot", "k_fread", 0x0064, "gto");
    run_proof_code_check("ShortCalls.lean", "fread", "sys_fread", 0x0911, "ppc");
    run_proof_code_check("ShortCalls.lean", "verslot", "k_version", 0x007C, "gto");
    run_proof_code_check("ShortCalls.lean", "version", "sys_version", 0x09AA, "ppc");
    run_proof_code_check("ShortCalls.lean", "kbslot", "k_kbhit", 0x002C, "gto");
    run_proof_code_check("ShortCalls.lean", "kbhit", "sys_kbhit", 0x0997, "ppc");
    run_proof_code_check("ShortCalls.lean", "getc", "k_getc", 0x0027, "ppc");
    run_proof_code_check("ConsolePutc.lean", "pcslot", "k_putc", 0x001C, "gto");
    run_proof_code_check("ConsolePutc.lean", "putc", "sys_putc", 0x06D2, "ppc");
    run_proof_code_check("ConsolePutc.lean", "icout", "i_cout", 0x030D, "gto");
    run_proof_code_check("ConsolePutc.lean", "conslot", "OS_CONPUT", 0x10F4, "gto");
    run_proof_code_check("ConsolePutc.lean", "conput", "con_put", 0x3A6F, "ppc");
    run_proof_code_check("ConsolePutc.lean", "scr", "scr_addr", 0x3C7F, "ppc");
    run_proof_code_check("ConsoleCtl.lean", "conctl", "con_newline", 0x3BF9, "ppc");
    run_proof_code_check("ConsoleLoop.lean", "scrloop", "scr_get", 0x3CCB, "ppc");
    make_image_inputs();
    for (size_t i = 0; i < sizeof image_cases / sizeof image_cases[0]; i++)
        run_image_case(&image_cases[i]);
    {
        size_t nl;
        char *lean = read_all("lean/Gp8/Fs/Trace.lean", &nl);
        for (size_t i = 0; i < sizeof trace_cases / sizeof trace_cases[0]; i++)
            run_trace_case(&trace_cases[i], lean);
        free(lean);
    }
    run_lean_cases();

    printf("\n%u assembler case(s), %u simulator case(s), 1 kernel boot, "
           "%u kernel program(s), %u flash image(s), %d check(s), %d failure(s)\n",
           (unsigned)(sizeof asm_cases / sizeof asm_cases[0]),
           (unsigned)(sizeof sim_cases / sizeof sim_cases[0]),
           (unsigned)(sizeof kernel_cases / sizeof kernel_cases[0]),
           (unsigned)(sizeof image_cases / sizeof image_cases[0]), checks, failures);
    if (recording)
        puts("golden files recorded");
    return failures ? 1 : 0;
}
