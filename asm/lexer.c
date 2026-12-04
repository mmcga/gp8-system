/* lexer.c - source scanning helpers, line splitting and diagnostics
 * (spec/asm.md sections 1 and 14).
 */
#include "asm_internal.h"

#include <stdlib.h>
#include <string.h>
/* ---- small string helpers ---------------------------------------------- */

Arena *asm_arena(Asm *a)
{
    return &a->arenas[a->arena_cur];
}

char *sdup(Asm *a, const char *s, size_t n)
{
    return arena_strndup(asm_arena(a), s, n);
}

char *upper(Asm *a, const char *s)
{
    char *u = sdup(a, s, strlen(s));
    for (char *p = u; *p; p++)
        if (*p >= 'a' && *p <= 'z')
            *p -= 32;
    return u;
}

char *lower(Asm *a, const char *s)
{
    char *u = sdup(a, s, strlen(s));
    for (char *p = u; *p; p++)
        if (*p >= 'A' && *p <= 'Z')
            *p += 32;
    return u;
}

const char *skip_space(const char *s)
{
    while (is_space((unsigned char)*s))
        s++;
    return s;
}

/* Python's str.strip(), as an arena copy. */
char *strip(Asm *a, const char *s)
{
    s = skip_space(s);
    size_t n = strlen(s);
    while (n && is_space((unsigned char)s[n - 1]))
        n--;
    return sdup(a, s, n);
}

bool blank(const char *s)
{
    return !*skip_space(s);
}

/* Length of s without its ';' comment (quotes respected). */
size_t comment_start(const char *s)
{
    char q = 0;
    size_t i = 0;
    while (s[i]) {
        char c = s[i];
        if (q) {
            if (c == '\\') {
                i += s[i + 1] ? 2 : 1;
                continue;
            }
            if (c == q)
                q = 0;
        } else if (c == '"' || c == '\'') {
            q = c;
        } else if (c == ';') {
            return i;
        }
        i++;
    }
    return i;
}

/* The first whitespace-separated word of s, and the text after it. */
char *first_word(Asm *a, const char *s, const char **rest)
{
    s = skip_space(s);
    const char *e = s;
    while (*e && !is_space((unsigned char)*e))
        e++;
    if (rest)
        *rest = skip_space(e);
    return sdup(a, s, (size_t)(e - s));
}
/* Split on commas outside quotes and parentheses. */
int split_args(Asm *a, const char *text, Line *line, char ***out, int *nout)
{
    int n = 0, cap = 8;
    char **args = arena_alloc(asm_arena(a), (size_t)cap * sizeof *args);
    Buf cur = {0};
    char q = 0;
    int depth = 0;
    for (size_t i = 0; text[i];) {
        char c = text[i];
        if (q) {
            buf_putc(&cur, c);
            if (c == '\\' && text[i + 1]) {
                buf_putc(&cur, text[i + 1]);
                i += 2;
                continue;
            }
            if (c == q)
                q = 0;
        } else if (c == '"' || c == '\'') {
            q = c;
            buf_putc(&cur, c);
        } else if (c == '(' || c == ')') {
            depth += c == '(' ? 1 : -1;
            buf_putc(&cur, c);
        } else if (c == ',' && depth == 0) {
            if (n == cap) {
                char **bigger = arena_alloc(asm_arena(a), (size_t)cap * 2 * sizeof *args);
                memcpy(bigger, args, (size_t)n * sizeof *args);
                args = bigger;
                cap *= 2;
            }
            args[n++] = strip(a, cur.s ? cur.s : "");
            cur.n = 0;
            if (cur.s)
                cur.s[0] = 0;
        } else {
            buf_putc(&cur, c);
        }
        i++;
    }
    if (q) {
        buf_free(&cur);
        return asm_fail(a, line, "unterminated quote");
    }
    char *last = strip(a, cur.s ? cur.s : "");
    buf_free(&cur);
    if (*last || n) {
        if (n == cap) {
            char **bigger = arena_alloc(asm_arena(a), (size_t)(cap + 1) * sizeof *args);
            memcpy(bigger, args, (size_t)n * sizeof *args);
            args = bigger;
        }
        args[n++] = last;
    }
    *out = args;
    *nout = n;
    return ST_OK;
}
/* ---- errors and source lines ------------------------------------------- */

int asm_fail(Asm *a, Line *line, const char *fmt, ...)
{
    Buf b = {0};
    va_list ap;
    va_start(ap, fmt);
    buf_vprintf(&b, fmt, ap);
    va_end(ap);
    free(a->err_msg);
    a->err_msg = b.s;
    a->err_line = line;
    return ST_ERR;
}

char *line_where(Asm *a, const Line *line)
{
    Buf b = {0};
    buf_printf(&b, "%s:%d", line->file, line->lineno);
    for (const Line *p = line->parent; p; p = p->parent)
        buf_printf(&b, " (from %s:%d)", p->file, p->lineno);
    char *s = sdup(a, b.s, b.n);
    buf_free(&b);
    return s;
}

int line_depth(const Line *line)
{
    int d = 0;
    for (const Line *p = line->parent; p; p = p->parent)
        d++;
    return d;
}

void record_error(Asm *a, Line *fallback)
{
    Line *line = a->err_line ? a->err_line : fallback;
    if (line)
        buf_printf(&a->errors, "%s: error: %s\n", line_where(a, line), a->err_msg);
    else
        buf_printf(&a->errors, "error: %s\n", a->err_msg);
    a->nerrors++;
    free(a->err_msg);
    a->err_msg = NULL;
    a->err_line = NULL;
}

/* Split a file's text into lines as Python's universal newlines and
 * str.splitlines() do. */
FileLines split_lines(Asm *a, const char *text, size_t len, const char *file)
{
    FileLines fl = {0};
    int cap = 64;
    fl.lines = malloc((size_t)cap * sizeof *fl.lines);
    size_t i = 0;
    while (i < len) {
        size_t start = i, brk = 0;
        while (i < len) {
            unsigned char c = (unsigned char)text[i];
            if (c == '\r') {
                brk = text[i + 1] == '\n' ? 2 : 1;
                break;
            }
            if (c == '\n' || c == 0x0B || c == 0x0C || (c >= 0x1C && c <= 0x1E)) {
                brk = 1;
                break;
            }
            if (c == 0xC2 && (unsigned char)text[i + 1] == 0x85) {
                brk = 2;
                break;
            }
            if (c == 0xE2 && (unsigned char)text[i + 1] == 0x80 &&
                    ((unsigned char)text[i + 2] == 0xA8 || (unsigned char)text[i + 2] == 0xA9)) {
                brk = 3;
                break;
            }
            i++;
        }
        if (fl.n == cap) {
            cap *= 2;
            fl.lines = realloc(fl.lines, (size_t)cap * sizeof *fl.lines);
        }
        fl.lines[fl.n] = (Line){arena_strndup(&a->perm, text + start, i - start), file,
                                fl.n + 1, NULL};
        fl.n++;
        i += brk;
    }
    return fl;
}
