/* util.c - see util.h. */
#include "util.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

#ifdef _WIN32
#include <direct.h>
#define getcwd _getcwd
#else
#include <unistd.h>
#endif

static void *xmalloc(size_t n)
{
    void *p = malloc(n ? n : 1);
    if (!p) {
        fputs("gp8asm: out of memory\n", stderr);
        exit(2);
    }
    return p;
}

static void *xrealloc(void *p, size_t n)
{
    p = realloc(p, n ? n : 1);
    if (!p) {
        fputs("gp8asm: out of memory\n", stderr);
        exit(2);
    }
    return p;
}

/* ---- arenas ------------------------------------------------------------ */

typedef union {
    long long l;
    long double d;
    void *p;
} Align;

struct ArenaBlock {
    ArenaBlock *next;
    size_t used, cap;
    Align data[];
};

void *arena_alloc(Arena *a, size_t n)
{
    n = (n + sizeof(Align) - 1) / sizeof(Align) * sizeof(Align);
    ArenaBlock *b = a->head;
    if (!b || b->used + n > b->cap) {
        size_t cap = n > 65536 ? n : 65536;
        b = xmalloc(sizeof *b + cap);
        b->next = a->head;
        b->used = 0;
        b->cap = cap;
        a->head = b;
    }
    void *p = (char *)b->data + b->used;
    b->used += n;
    return p;
}

char *arena_strndup(Arena *a, const char *s, size_t n)
{
    char *p = arena_alloc(a, n + 1);
    memcpy(p, s, n);
    p[n] = 0;
    return p;
}

char *arena_strdup(Arena *a, const char *s)
{
    return arena_strndup(a, s, strlen(s));
}

char *arena_printf(Arena *a, const char *fmt, ...)
{
    Buf b = {0};
    va_list ap;
    va_start(ap, fmt);
    buf_vprintf(&b, fmt, ap);
    va_end(ap);
    char *p = arena_strndup(a, b.s ? b.s : "", b.n);
    buf_free(&b);
    return p;
}

void arena_free(Arena *a)
{
    while (a->head) {
        ArenaBlock *next = a->head->next;
        free(a->head);
        a->head = next;
    }
}

/* ---- growable strings -------------------------------------------------- */

static void buf_reserve(Buf *b, size_t extra)
{
    if (b->n + extra + 1 > b->cap) {
        size_t cap = b->cap ? b->cap : 64;
        while (cap < b->n + extra + 1)
            cap *= 2;
        b->s = xrealloc(b->s, cap);
        b->cap = cap;
    }
}

void buf_putn(Buf *b, const char *s, size_t n)
{
    buf_reserve(b, n);
    memcpy(b->s + b->n, s, n);
    b->n += n;
    b->s[b->n] = 0;
}

void buf_putc(Buf *b, char c)
{
    buf_putn(b, &c, 1);
}

void buf_puts(Buf *b, const char *s)
{
    buf_putn(b, s, strlen(s));
}

void buf_vprintf(Buf *b, const char *fmt, va_list ap)
{
    va_list ap2;
    va_copy(ap2, ap);
    int n = vsnprintf(NULL, 0, fmt, ap2);
    va_end(ap2);
    if (n < 0)
        return;
    buf_reserve(b, (size_t)n);
    vsnprintf(b->s + b->n, (size_t)n + 1, fmt, ap);
    b->n += (size_t)n;
}

void buf_printf(Buf *b, const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    buf_vprintf(b, fmt, ap);
    va_end(ap);
}

void buf_free(Buf *b)
{
    free(b->s);
    b->s = NULL;
    b->n = b->cap = 0;
}

/* ---- string map -------------------------------------------------------- */

static uint32_t hash_str(const char *s)
{
    uint32_t h = 2166136261u;
    while (*s)
        h = (h ^ (uint8_t)*s++) * 16777619u;
    return h;
}

static int find_slot(const Map *m, const char *key, uint32_t h)
{
    uint32_t mask = (uint32_t)m->index_cap - 1;
    for (uint32_t i = h & mask;; i = (i + 1) & mask) {
        int k = m->index[i];
        if (k < 0 || (m->e[k].hash == h && !strcmp(m->e[k].key, key)))
            return (int)i;
    }
}

MapEntry *map_get(const Map *m, const char *key)
{
    if (!m->index_cap)
        return NULL;
    int k = m->index[find_slot(m, key, hash_str(key))];
    return k < 0 ? NULL : &m->e[k];
}

bool map_has(const Map *m, const char *key)
{
    return map_get(m, key) != NULL;
}

MapEntry *map_put(Map *m, const char *key)
{
    MapEntry *found = map_get(m, key);
    if (found)
        return found;
    if ((m->n + 1) * 2 > m->index_cap) {
        int cap = m->index_cap ? m->index_cap * 2 : 16;
        free(m->index);
        m->index = xmalloc((size_t)cap * sizeof *m->index);
        m->index_cap = cap;
        for (int i = 0; i < cap; i++)
            m->index[i] = -1;
        for (int k = 0; k < m->n; k++)
            m->index[find_slot(m, m->e[k].key, m->e[k].hash)] = k;
    }
    if (m->n == m->cap) {
        m->cap = m->cap ? m->cap * 2 : 16;
        m->e = xrealloc(m->e, (size_t)m->cap * sizeof *m->e);
    }
    uint32_t h = hash_str(key);
    MapEntry *e = &m->e[m->n];
    size_t len = strlen(key);
    e->key = xmalloc(len + 1);
    memcpy(e->key, key, len + 1);
    e->hash = h;
    e->ival = 0;
    e->pval = NULL;
    m->index[find_slot(m, key, h)] = m->n++;
    return e;
}

void map_free(Map *m)
{
    for (int k = 0; k < m->n; k++)
        free(m->e[k].key);
    free(m->e);
    free(m->index);
    memset(m, 0, sizeof *m);
}

/* ---- characters -------------------------------------------------------- */

bool is_space(int c)
{
    return c == ' ' || (c >= '\t' && c <= '\r') || (c >= 0x1C && c <= 0x1F);
}

bool is_alpha_(int c)
{
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_';
}

bool is_word(int c)
{
    return is_alpha_(c) || (c >= '0' && c <= '9') || (c & 0x80);
}

bool is_hex(int c)
{
    return hex_value(c) >= 0;
}

int hex_value(int c)
{
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

int utf8_decode(const char *s, uint32_t *cp)
{
    const uint8_t *u = (const uint8_t *)s;
    int n = u[0] < 0x80 ? 1 : u[0] >= 0xF0 ? 4 : u[0] >= 0xE0 ? 3 : u[0] >= 0xC0 ? 2 : 1;
    uint32_t v = n == 1 ? u[0] : u[0] & (0x7F >> n);
    for (int i = 1; i < n; i++) {
        if ((u[i] & 0xC0) != 0x80) {
            *cp = u[0];
            return 1;
        }
        v = v << 6 | (u[i] & 0x3F);
    }
    *cp = v;
    return n;
}

int utf8_len(const char *s)
{
    uint32_t cp;
    return utf8_decode(s, &cp);
}

/* ---- files and paths --------------------------------------------------- */

char *read_file(const char *path, size_t *len)
{
    FILE *f = fopen(path, "rb");
    if (!f)
        return NULL;
    size_t cap = 65536, n = 0;
    char *buf = xmalloc(cap + 1);
    for (;;) {
        n += fread(buf + n, 1, cap - n, f);
        if (n < cap)
            break;
        cap *= 2;
        buf = xrealloc(buf, cap + 1);
    }
    bool bad = ferror(f);
    fclose(f);
    if (bad) {
        free(buf);
        return NULL;
    }
    buf[n] = 0;
    *len = n;
    return buf;
}

bool is_file(const char *path)
{
    struct stat st;
    return stat(path, &st) == 0 && S_ISREG(st.st_mode);
}

bool path_exists(const char *path)
{
    struct stat st;
    return stat(path, &st) == 0;
}

#ifdef _WIN32
#define SEP '\\'
static bool is_sep(int c) { return c == '/' || c == '\\'; }
#else
#define SEP '/'
static bool is_sep(int c) { return c == '/'; }
#endif

static bool is_absolute(const char *p)
{
#ifdef _WIN32
    if (((p[0] >= 'A' && p[0] <= 'Z') || (p[0] >= 'a' && p[0] <= 'z')) && p[1] == ':')
        return true;
#endif
    return is_sep(p[0]);
}

char *path_abs(const char *path)
{
#ifdef _WIN32
    char *full = _fullpath(NULL, path, 0);
    if (full)
        return full;
#endif
    /* Join with the working directory, then normalize "." and "..". */
    Buf b = {0};
    if (!is_absolute(path)) {
        char cwd[4096];
        if (getcwd(cwd, sizeof cwd))
            buf_puts(&b, cwd);
        buf_putc(&b, SEP);
    }
    buf_puts(&b, path);
    char *s = b.s, *out = xmalloc(b.n + 2);
    size_t n = 0;
    for (const char *p = s; *p;) {
        while (is_sep(*p))
            p++;
        const char *start = p;
        while (*p && !is_sep(*p))
            p++;
        size_t len = (size_t)(p - start);
        if (len == 0 || (len == 1 && start[0] == '.'))
            continue;
        if (len == 2 && start[0] == '.' && start[1] == '.') {
            while (n > 0 && out[n - 1] != SEP)
                n--;
            if (n > 0)
                n--;
            continue;
        }
        out[n++] = SEP;
        memcpy(out + n, start, len);
        n += len;
    }
    if (n == 0)
        out[n++] = SEP;
    out[n] = 0;
    buf_free(&b);
    return out;
}

char *path_dirname(const char *path)
{
    size_t n = strlen(path);
    while (n > 0 && !is_sep(path[n - 1]))
        n--;
    size_t keep = n;
    while (keep > 1 && is_sep(path[keep - 1]))   /* drop trailing separators */
        keep--;
    if (keep == 1 && n > 0)
        keep = 1;
    char *d = xmalloc(keep + 1);
    memcpy(d, path, keep);
    d[keep] = 0;
    return d;
}

char *path_join(const char *dir, const char *name)
{
    if (is_absolute(name) || !*dir) {
        char *p = xmalloc(strlen(name) + 1);
        strcpy(p, name);
        return p;
    }
    Buf b = {0};
    buf_puts(&b, dir);
    if (!is_sep(dir[strlen(dir) - 1]))
        buf_putc(&b, SEP);
    buf_puts(&b, name);
    return b.s;
}

const char *path_ext(const char *path)
{
    const char *base = path;
    for (const char *p = path; *p; p++)
        if (is_sep(*p))
            base = p + 1;
    while (*base == '.')
        base++;
    const char *dot = strrchr(base, '.');
    return dot;
}
