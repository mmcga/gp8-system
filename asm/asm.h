/* asm.h - the GP-8 assembler (spec/asm.md).
 *
 * A multi-pass macro assembler. Each pass assembles the whole program from
 * scratch using the symbol values of the pass before; passes repeat until
 * no symbol changes. That lets macros pick short or long code by distance
 * and lets unreferenced .func blocks drop out.
 */
#ifndef GP8_ASM_H
#define GP8_ASM_H

#include "util.h"

#define FLASH_TOP 0x7FFFF
#define MAX_PASSES 40

/* Outcome of processing a statement or a block of lines. */
enum {
    ST_OK,
    ST_ERR,       /* an error, described by Asm.err_msg / err_line */
    ST_EXITM,     /* .exitm: leave the innermost macro */
    ST_END,       /* .end: stop the pass */
    ST_STOPFILE   /* .once in a file already read: leave the file */
};

typedef struct Line {
    const char *text;
    const char *file;
    int lineno;
    struct Line *parent;    /* the macro invocation this line came from */
} Line;

typedef struct {
    const char *name;
    const char *dflt;       /* NULL: required */
} Param;

typedef struct {
    const char *name;       /* upper case */
    Param *params;
    int nparams;
    Line *body;
    int nbody;
} Macro;

typedef struct {
    int64_t addr;
    const uint8_t *data;
    int len;
    Line *line;
} ListEntry;

typedef struct {
    const char *kind;       /* IFZ, IFNZ or DO */
    const char *id;
    Line *line;
    bool had_else;
} Structure;

typedef struct {
    Line *lines;
    int n;
} FileLines;

typedef struct {
    const char *name;
    int64_t addr;
} FuncRef;

typedef struct {
    FuncRef *f;
    int n, cap;
} FuncList;

typedef struct Asm {
    /* Options */
    const char **incs;
    int nincs;
    Map defines;            /* name -> value, in order */
    bool prelude, strip;
    const char *libdir;

    /* Kept across passes */
    Arena perm;
    Map files;              /* path -> FileLines */
    Map uid_map;            /* expansion site -> stable number */
    const char *main_name, *main_dir;
    FileLines main;
    Arena arenas[2];        /* this pass's and the previous pass's */
    int arena_cur;

    /* Pass state */
    int pass_no;
    bool first_pass;
    Map symbols[2];         /* this pass and the previous one */
    int sym_cur;
    Map *prev;              /* previous pass's symbols (empty in pass 1) */
    Map setsyms;
    Map macros[2];
    Map *prev_macros;
    Map prev_live;          /* blocks to keep; valid when have_live */
    bool have_live;
    Map refs;               /* block ("" = top level) -> Map of names */
    Map owner;              /* symbol -> block */
    const char *func;       /* the .func block being assembled */
    FuncList funcs_in;      /* blocks assembled, with addresses */
    FuncList funcs_out;     /* blocks dropped */
    Map once_seen;
    bool reserved[256], prev_reserved[256], ram_used[256];
    Map pool_used;          /* pool -> bool[256] */
    const char *pool;
    int bank_next;
    Map bank_map;           /* name -> first bank; pval: count */
    int64_t rbase;
    int16_t *image;         /* FLASH_TOP + 1 entries; -1 = no byte */
    int image_count;
    ListEntry *listing;
    int nlisting, caplisting;
    Buf errors;             /* one message per line */
    int nerrors;
    Buf warnings;
    int64_t pc, stmt_pc;
    const char *scope;
    Map exp_count;
    Structure *structs;
    int nstructs, capstructs;
    const char *skip_op;    /* SKZ/SKN waiting for its one-byte successor */
    Line *skip_line;
    bool skipcheck;
    int include_depth;
    Map segs;               /* segment -> location counter */
    const char *cur_seg;
    int64_t code_end, prev_code_end;

    /* The error being raised */
    char *err_msg;
    Line *err_line;
} Asm;

/* asm.c */
void asm_init(Asm *a);
void asm_free(Asm *a);
/* Assemble a file; returns the number of errors (0 = success). */
int asm_file(Asm *a, const char *path);
Arena *asm_arena(Asm *a);
int asm_fail(Asm *a, Line *line, const char *fmt, ...);
char *line_where(Asm *a, const Line *line);
int line_depth(const Line *line);
int asm_lookup(Asm *a, const char *name, Line *line, int64_t *value);
bool asm_is_defined(Asm *a, const char *name);
void asm_binary(Asm *a, bool full, uint8_t **data, size_t *len);
void asm_hex(Asm *a, Buf *out);
void asm_listing(Asm *a, Buf *out);

/* expr.c */
int asm_eval(Asm *a, const char *text, Line *line, int64_t *value);
/* Decode the body of a string or character literal into bytes. */
int asm_unescape(Asm *a, const char *s, size_t n, Line *line, Buf *out);
int asm_parse_number(Asm *a, const char *t, size_t n, Line *line, int64_t *value);
size_t match_string(const char *s);   /* "..." at s; 0 if none */
size_t match_char(const char *s);     /* '...' at s; 0 if none */
/* Python's repr() of a string, for messages that quote source text. */
const char *py_repr(Asm *a, const char *s, size_t n, size_t max_chars);

#endif
