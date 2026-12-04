/* util.h - small helpers for the assembler: arenas, growable strings, an
 * insertion-ordered string map, character classes, files and paths.
 */
#ifndef GP8_UTIL_H
#define GP8_UTIL_H

#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* ---- arenas: many small allocations freed together --------------------- */

typedef struct ArenaBlock ArenaBlock;
typedef struct {
    ArenaBlock *head;
} Arena;

void *arena_alloc(Arena *a, size_t n);
char *arena_strndup(Arena *a, const char *s, size_t n);
char *arena_strdup(Arena *a, const char *s);
char *arena_printf(Arena *a, const char *fmt, ...);
void arena_free(Arena *a);

/* ---- growable strings -------------------------------------------------- */

typedef struct {
    char *s;
    size_t n, cap;
} Buf;

void buf_putc(Buf *b, char c);
void buf_putn(Buf *b, const char *s, size_t n);
void buf_puts(Buf *b, const char *s);
void buf_printf(Buf *b, const char *fmt, ...);
void buf_vprintf(Buf *b, const char *fmt, va_list ap);
void buf_free(Buf *b);

/* ---- string map: keeps insertion order --------------------------------- */

typedef struct {
    char *key;
    uint32_t hash;
    int64_t ival;
    void *pval;
} MapEntry;

typedef struct {
    MapEntry *e;
    int n, cap;
    int *index;
    int index_cap;
} Map;

MapEntry *map_get(const Map *m, const char *key);
MapEntry *map_put(Map *m, const char *key);   /* get, or insert zeroed */
bool map_has(const Map *m, const char *key);
void map_free(Map *m);

/* ---- characters -------------------------------------------------------- */

/* Python's str.isspace() for the characters that occur in sources. */
bool is_space(int c);
/* A regular-expression \w character; bytes of multi-byte UTF-8 count. */
bool is_word(int c);
bool is_alpha_(int c);
bool is_hex(int c);
int hex_value(int c);
/* Length in bytes of the UTF-8 character that starts at s (1 if invalid). */
int utf8_len(const char *s);
/* Decode one UTF-8 character; returns its length and stores the code
 * point. */
int utf8_decode(const char *s, uint32_t *cp);

/* ---- files and paths --------------------------------------------------- */

/* Read a whole file; NULL if it cannot be read. */
char *read_file(const char *path, size_t *len);
bool is_file(const char *path);
/* Python's os.path.abspath, dirname and join. Results are malloc'd. */
char *path_abs(const char *path);
char *path_dirname(const char *path);
char *path_join(const char *dir, const char *name);
bool path_exists(const char *path);
/* The extension of os.path.splitext: the last '.' of the base name that is
 * not a leading dot; NULL if none. */
const char *path_ext(const char *path);

#endif
