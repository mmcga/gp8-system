/* expr.c - assembler expressions (spec/asm.md section 3): literals,
 * symbols, operators with C precedence, and lo/hi/defined/strlen.
 */
#include "asm.h"

#include <stdlib.h>
#include <string.h>

enum { T_NUM, T_CHR, T_STR, T_ID, T_OP };

typedef struct {
    int kind;
    const char *s;
    size_t n;
} Tok;

typedef struct {
    Asm *a;
    Line *line;
    Tok *t;
    int nt, i;
} Parser;

/* Python's repr() of the first max_chars characters of s, for messages. */
const char *py_repr(Asm *a, const char *s, size_t n, size_t max_chars)
{
    size_t end = 0;
    for (size_t chars = 0; end < n && chars < max_chars; chars++)
        end += (size_t)utf8_len(s + end);
    if (end > n)
        end = n;
    bool single = memchr(s, '\'', end) != NULL, dbl = memchr(s, '"', end) != NULL;
    char q = single && !dbl ? '"' : '\'';
    Buf b = {0};
    buf_putc(&b, q);
    for (size_t i = 0; i < end; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c == '\\' || c == (unsigned char)q)
            buf_printf(&b, "\\%c", c);
        else if (c == '\n')
            buf_puts(&b, "\\n");
        else if (c == '\r')
            buf_puts(&b, "\\r");
        else if (c == '\t')
            buf_puts(&b, "\\t");
        else if (c < 0x20 || c == 0x7F)
            buf_printf(&b, "\\x%02x", c);
        else
            buf_putc(&b, (char)c);
    }
    buf_putc(&b, q);
    const char *r = arena_strndup(asm_arena(a), b.s, b.n);
    buf_free(&b);
    return r;
}

/* ---- literals ---------------------------------------------------------- */

static const struct {
    char c;
    uint8_t value;
} escapes[] = {
    {'n', 10}, {'r', 13}, {'t', 9}, {'0', 0}, {'\\', 92}, {'\'', 39},
    {'"', 34}, {'f', 12}, {'e', 27}, {'a', 7}, {'b', 8},
};

int asm_unescape(Asm *a, const char *s, size_t n, Line *line, Buf *out)
{
    size_t i = 0;
    while (i < n) {
        if (s[i] == '\\' && i + 1 < n) {
            char c = s[i + 1];
            if (c == 'x') {
                if (i + 4 <= n && is_hex(s[i + 2]) && is_hex(s[i + 3])) {
                    buf_putc(out, (char)(hex_value(s[i + 2]) << 4 | hex_value(s[i + 3])));
                    i += 4;
                    continue;
                }
                return asm_fail(a, line, "bad \\x escape");
            }
            size_t k;
            for (k = 0; k < sizeof escapes / sizeof escapes[0]; k++)
                if (escapes[k].c == c)
                    break;
            if (k == sizeof escapes / sizeof escapes[0])
                return asm_fail(a, line, "unknown escape \\%.*s", utf8_len(s + i + 1), s + i + 1);
            buf_putc(out, (char)escapes[k].value);
            i += 2;
            continue;
        }
        uint32_t cp;
        int len = utf8_decode(s + i, &cp);
        if (cp > 255)
            return asm_fail(a, line, "character %s is not an 8-bit character", py_repr(a, s + i, (size_t)len, 1));
        buf_putc(out, (char)cp);
        i += (size_t)len;
    }
    return ST_OK;
}

/* "(?:\\.|[^\\"])*" */
size_t match_string(const char *s)
{
    if (s[0] != '"')
        return 0;
    size_t j = 1;
    for (;;) {
        if (!s[j])
            return 0;
        if (s[j] == '"')
            return j + 1;
        if (s[j] == '\\') {
            if (!s[j + 1])
                return 0;
            j += 1 + (size_t)utf8_len(s + j + 1);
        } else {
            j++;
        }
    }
}

/* '(?:\\x[0-9A-Fa-f]{2}|\\.|[^\\'])' */
size_t match_char(const char *s)
{
    if (s[0] != '\'' || !s[1])
        return 0;
    if (s[1] == '\\') {
        if (s[2] == 'x' && is_hex(s[3]) && is_hex(s[4]) && s[5] == '\'')
            return 6;
        if (s[2]) {
            size_t k = 2 + (size_t)utf8_len(s + 2);
            if (s[k] == '\'')
                return k + 1;
        }
        return 0;
    }
    if (s[1] == '\'')
        return 0;
    size_t k = 1 + (size_t)utf8_len(s + 1);
    return s[k] == '\'' ? k + 1 : 0;
}

static bool is_digit(int c) { return c >= '0' && c <= '9'; }
static bool is_hexu(int c) { return is_hex(c) || c == '_'; }

/* The number alternatives, in the order the original assembler tries
 * them: 0x.., $.., 0b.., ..h, decimal. */
static size_t match_number(const char *s)
{
    size_t n;
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X') && is_hexu(s[2])) {
        for (n = 3; is_hexu(s[n]); n++)
            ;
        return n;
    }
    if (s[0] == '$' && is_hex(s[1])) {
        for (n = 2; is_hexu(s[n]); n++)
            ;
        return n;
    }
    if (s[0] == '0' && (s[1] == 'b' || s[1] == 'B') &&
            (s[2] == '0' || s[2] == '1' || s[2] == '_')) {
        for (n = 3; s[n] == '0' || s[n] == '1' || s[n] == '_'; n++)
            ;
        return n;
    }
    if (!is_digit(s[0]))
        return 0;
    for (n = 1; is_hexu(s[n]); n++)
        ;
    if ((s[n] == 'h' || s[n] == 'H') && !is_word((unsigned char)s[n + 1]))
        return n + 1;
    for (n = 1; is_digit(s[n]) || s[n] == '_'; n++)
        ;
    return n;
}

int asm_parse_number(Asm *a, const char *t, size_t n, Line *line, int64_t *value)
{
    char digits[128];
    size_t k = 0;
    for (size_t i = 0; i < n && k + 1 < sizeof digits; i++)
        if (t[i] != '_')
            digits[k++] = t[i];
    digits[k] = 0;
    int base = 10;
    const char *d = digits;
    if (k >= 2 && d[0] == '0' && (d[1] == 'x' || d[1] == 'X')) {
        base = 16; d += 2;
    } else if (d[0] == '$') {
        base = 16; d += 1;
    } else if (k >= 2 && d[0] == '0' && (d[1] == 'b' || d[1] == 'B')) {
        base = 2; d += 2;
    } else if (k && (d[k - 1] == 'h' || d[k - 1] == 'H')) {
        base = 16; digits[--k] = 0;
    }
    if (!*d)
        return asm_fail(a, line, "bad number '%.*s'", (int)n, t);
    uint64_t v = 0;
    for (; *d; d++) {
        int dv = hex_value(*d);
        if (dv < 0 || dv >= base)
            return asm_fail(a, line, "bad number '%.*s'", (int)n, t);
        v = v * (uint64_t)base + (uint64_t)dv;
    }
    *value = (int64_t)v;
    return ST_OK;
}

/* ---- tokens ------------------------------------------------------------ */

static size_t match_ident(const char *s)
{
    size_t n = s[0] == '.' ? 1 : 0;
    if (!is_alpha_((unsigned char)s[n]))
        return 0;
    for (n++; is_alpha_((unsigned char)s[n]) || is_digit(s[n]) || s[n] == '.'; n++)
        ;
    return n;
}

static size_t match_op(const char *s)
{
    static const char *const two[] = {"<<", ">>", "<=", ">=", "==", "!=", "&&", "||"};
    for (size_t i = 0; i < sizeof two / sizeof two[0]; i++)
        if (s[0] == two[i][0] && s[1] == two[i][1])
            return 2;
    return s[0] && strchr("-+*/%&|^~!()<>,$", s[0]) ? 1 : 0;
}

static int tokenize(Asm *a, const char *text, Line *line, Tok **out, int *nout)
{
    int n = 0, cap = 16;
    Tok *t = malloc((size_t)cap * sizeof *t);
    for (size_t pos = 0; text[pos];) {
        if (is_space((unsigned char)text[pos])) {
            pos++;
            continue;
        }
        Tok tok = {0, text + pos, 0};
        if ((tok.n = match_number(text + pos)))
            tok.kind = T_NUM;
        else if ((tok.n = match_char(text + pos)))
            tok.kind = T_CHR;
        else if ((tok.n = match_string(text + pos)))
            tok.kind = T_STR;
        else if ((tok.n = match_ident(text + pos)))
            tok.kind = T_ID;
        else if ((tok.n = match_op(text + pos)))
            tok.kind = T_OP;
        else {
            free(t);
            return asm_fail(a, line, "cannot parse expression near %s", py_repr(a, text + pos, strlen(text + pos), 12));
        }
        if (n == cap) {
            cap *= 2;
            t = realloc(t, (size_t)cap * sizeof *t);
        }
        t[n++] = tok;
        pos += tok.n;
    }
    *out = t;
    *nout = n;
    return ST_OK;
}

static bool tok_is(const Tok *t, const char *op)
{
    return t && t->kind == T_OP && t->n == strlen(op) && !memcmp(t->s, op, t->n);
}

static Tok *peek(Parser *p)
{
    return p->i < p->nt ? &p->t[p->i] : NULL;
}

static int expect(Parser *p, const char *op)
{
    Tok *t = peek(p);
    p->i++;
    if (!tok_is(t, op))
        return asm_fail(p->a, p->line, "expected %s in expression", py_repr(p->a, op, strlen(op), 99));
    return ST_OK;
}

/* ---- evaluation -------------------------------------------------------- */

/* Python's >>: floor division by a power of two, for any sign. */
static int64_t shift_right(int64_t v, int64_t n)
{
    if (n >= 63)
        return v < 0 ? -1 : 0;
    return v >= 0 ? v >> n : -(((-(v + 1)) >> n) + 1);
}

static int64_t shift_left(int64_t v, int64_t n)
{
    return n >= 64 ? 0 : (int64_t)((uint64_t)v << n);
}

static const char *const levels[][4] = {
    {"||"}, {"&&"}, {"|"}, {"^"}, {"&"}, {"==", "!="},
    {"<", "<=", ">", ">="}, {"<<", ">>"}, {"+", "-"}, {"*", "/", "%"},
};
#define NLEVELS ((int)(sizeof levels / sizeof levels[0]))

static int binary(Parser *p, int level, int64_t *v);

static int apply(Parser *p, const char *op, int64_t x, int64_t y, int64_t *v)
{
    if (!strcmp(op, "||")) *v = x || y;
    else if (!strcmp(op, "&&")) *v = x && y;
    else if (!strcmp(op, "|")) *v = x | y;
    else if (!strcmp(op, "^")) *v = x ^ y;
    else if (!strcmp(op, "&")) *v = x & y;
    else if (!strcmp(op, "==")) *v = x == y;
    else if (!strcmp(op, "!=")) *v = x != y;
    else if (!strcmp(op, "<")) *v = x < y;
    else if (!strcmp(op, "<=")) *v = x <= y;
    else if (!strcmp(op, ">")) *v = x > y;
    else if (!strcmp(op, ">=")) *v = x >= y;
    else if (!strcmp(op, "<<") || !strcmp(op, ">>")) {
        if (y < 0)
            return asm_fail(p->a, p->line, "negative shift count");
        *v = op[0] == '<' ? shift_left(x, y) : shift_right(x, y);
    }
    else if (!strcmp(op, "+")) *v = (int64_t)((uint64_t)x + (uint64_t)y);
    else if (!strcmp(op, "-")) *v = (int64_t)((uint64_t)x - (uint64_t)y);
    else if (!strcmp(op, "*")) *v = (int64_t)((uint64_t)x * (uint64_t)y);
    else {                                  /* / and %: truncating, like C */
        if (y == 0)
            return asm_fail(p->a, p->line, "division by zero");
        if (x == INT64_MIN && y == -1)
            *v = op[0] == '/' ? x : 0;
        else
            *v = op[0] == '/' ? x / y : x % y;
    }
    return ST_OK;
}

static int unary(Parser *p, int64_t *v);

static int primary(Parser *p, int64_t *v)
{
    Tok *t = peek(p);
    p->i++;
    if (!t)
        return asm_fail(p->a, p->line, "unexpected None in expression");
    switch (t->kind) {
    case T_NUM:
        return asm_parse_number(p->a, t->s, t->n, p->line, v);
    case T_CHR: {
        Buf b = {0};
        int st = asm_unescape(p->a, t->s + 1, t->n - 2, p->line, &b);
        if (st == ST_OK && b.n != 1)
            st = asm_fail(p->a, p->line, "bad character literal %.*s", (int)t->n, t->s);
        if (st == ST_OK)
            *v = (uint8_t)b.s[0];
        buf_free(&b);
        return st;
    }
    case T_STR:
        return asm_fail(p->a, p->line, "string not allowed here");
    case T_OP:
        if (tok_is(t, "(")) {
            int st = binary(p, 0, v);
            return st ? st : expect(p, ")");
        }
        if (tok_is(t, "$")) {
            *v = p->a->stmt_pc;
            return ST_OK;
        }
        return asm_fail(p->a, p->line, "unexpected %s in expression", py_repr(p->a, t->s, t->n, t->n));
    }
    /* An identifier: a function call or a symbol. */
    char name[256];
    size_t n = t->n < sizeof name - 1 ? t->n : sizeof name - 1;
    memcpy(name, t->s, n);
    name[n] = 0;
    char fn[8] = "";
    if (n < sizeof fn)
        for (size_t i = 0; i <= n; i++)
            fn[i] = (char)(name[i] >= 'A' && name[i] <= 'Z' ? name[i] + 32 : name[i]);
    if (tok_is(peek(p), "(") && (!strcmp(fn, "lo") || !strcmp(fn, "hi") || !strcmp(fn, "low") ||
            !strcmp(fn, "high") || !strcmp(fn, "defined") || !strcmp(fn, "strlen"))) {
        p->i++;
        Tok *arg = peek(p);
        if (!strcmp(fn, "defined")) {
            p->i++;
            if (!arg || arg->kind != T_ID)
                return asm_fail(p->a, p->line, "defined() needs a symbol");
            char sym[256];
            size_t k = arg->n < sizeof sym - 1 ? arg->n : sizeof sym - 1;
            memcpy(sym, arg->s, k);
            sym[k] = 0;
            *v = asm_is_defined(p->a, sym);
            return expect(p, ")");
        }
        if (!strcmp(fn, "strlen")) {
            p->i++;
            if (!arg || arg->kind != T_STR)
                return asm_fail(p->a, p->line, "strlen() needs a string");
            Buf b = {0};
            int st = asm_unescape(p->a, arg->s + 1, arg->n - 2, p->line, &b);
            *v = (int64_t)b.n;
            buf_free(&b);
            return st ? st : expect(p, ")");
        }
        int st = binary(p, 0, v);
        if (st == ST_OK)
            st = expect(p, ")");
        if (st == ST_OK)
            *v = fn[0] == 'l' ? (*v & 0xFF) : (shift_right(*v, 8) & 0xFF);
        return st;
    }
    return asm_lookup(p->a, name, p->line, v);
}

static int unary(Parser *p, int64_t *v)
{
    Tok *t = peek(p);
    if (t && t->kind == T_OP && t->n == 1 && strchr("-+~!", t->s[0])) {
        p->i++;
        int st = unary(p, v);
        if (st)
            return st;
        switch (t->s[0]) {
        case '-': *v = (int64_t)(0 - (uint64_t)*v); break;
        case '~': *v = ~*v; break;
        case '!': *v = !*v; break;
        }
        return ST_OK;
    }
    return primary(p, v);
}

static int binary(Parser *p, int level, int64_t *v)
{
    if (level == NLEVELS)
        return unary(p, v);
    int st = binary(p, level + 1, v);
    while (st == ST_OK) {
        Tok *t = peek(p);
        const char *op = NULL;
        for (int k = 0; k < 4 && levels[level][k]; k++)
            if (tok_is(t, levels[level][k]))
                op = levels[level][k];
        if (!op)
            break;
        p->i++;
        int64_t r;
        st = binary(p, level + 1, &r);
        if (st == ST_OK)
            st = apply(p, op, *v, r, v);
    }
    return st;
}

int asm_eval(Asm *a, const char *text, Line *line, int64_t *value)
{
    Parser p = {a, line, NULL, 0, 0};
    int st = tokenize(a, text, line, &p.t, &p.nt);
    if (st)
        return st;
    if (p.nt == 0)
        st = asm_fail(a, line, "missing expression");
    else
        st = binary(&p, 0, value);
    if (st == ST_OK && p.i != p.nt)
        st = asm_fail(a, line, "unexpected %s in expression", py_repr(a, p.t[p.i].s, p.t[p.i].n, p.t[p.i].n));
    free(p.t);
    return st;
}
