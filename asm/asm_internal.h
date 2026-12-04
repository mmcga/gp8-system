/* asm_internal.h - interfaces shared between the assembler modules.
 *
 * asm.h is the public assembler API used by gp8asm and the tests. This
 * header is private to the implementation: it lets one module call the
 * helpers that live in another. The module comments below say where each
 * group is defined.
 */
#ifndef GP8_ASM_INTERNAL_H
#define GP8_ASM_INTERNAL_H

#include "asm.h"

/* lexer.c - scanning, source lines and diagnostics. */
char *sdup(Asm *a, const char *s, size_t n);
char *upper(Asm *a, const char *s);
char *lower(Asm *a, const char *s);
const char *skip_space(const char *s);
char *strip(Asm *a, const char *s);
bool blank(const char *s);
size_t comment_start(const char *s);
char *first_word(Asm *a, const char *s, const char **rest);
int split_args(Asm *a, const char *text, Line *line, char ***out, int *nout);
FileLines split_lines(Asm *a, const char *text, size_t len, const char *file);
void record_error(Asm *a, Line *fallback);

/* symbols.c - symbols and scope. */
Map *symbols(Asm *a);
Map *ref_set(Asm *a, const char *block);
int define(Asm *a, const char *name, int64_t value, Line *line, bool redefinable);

/* files.c - include search and the file cache. */
int find_file(Asm *a, const char *name, Line *line, const char **found);
int include(Asm *a, const char *name, Line *line);

/* statement.c - instructions and statement dispatch. */
int opcode_of(const char *up);
bool is_struct_word(const char *up);
int statement(Asm *a, char *text, Line *line);

/* process.c - the statement loop, conditionals and repetition. */
int collect(Asm *a, Line *lines, int n, int i, const char *opener,
            const char *closer, Line *line, Line **body, int *nbody, int *next);
int process(Asm *a, Line *lines, int n);

/* macros.c - macro definitions and structured control words. */
int define_macro(Asm *a, Line *lines, int n, int i, const char *rest,
                 Line *line, bool active, int *next);
int guarded(Asm *a, Line *line, const Macro *m, const char *word,
            const char *arg);

/* directives.c - assembler directives. */
int directive(Asm *a, const char *d, const char *arg, Line *line);

/* alloc.c - .func blocks, liveness, scratch RAM and banks. */
int func_block(Asm *a, const char *rest, Line *body, int nbody, Line *line);
void compute_live(Asm *a);
bool *pool_window(Asm *a, const char *pool);
int alloc_ram(Asm *a, int64_t size, Line *line, const char *what, bool common,
              int64_t *out);
int take_banks(Asm *a, int64_t n, Line *line, const char *what, int64_t *first);
void free_pools(Asm *a);

/* output.c - flash image, listing and products. */
void add_listing(Asm *a, int64_t addr, const uint8_t *data, int len, Line *line);
int emit(Asm *a, const uint8_t *data, int len, Line *line);
int byte_value(Asm *a, int64_t v, Line *line, const char *what, uint8_t *out);

#endif
