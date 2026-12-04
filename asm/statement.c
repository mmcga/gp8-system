/* statement.c - labels, assignments, instructions and statement dispatch
 * (spec/asm.md sections 1, 2 and 4).
 */
#include "asm_internal.h"
#include "opcodes.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char *const mnemonic[GP8_NUM_OPCODES] = {
#define OP(code, name, len) [code] = #name,
    GP8_OPCODES(OP)
#undef OP
};

static const uint8_t length[GP8_NUM_OPCODES] = {
#define OP(code, name, len) [code] = len,
    GP8_OPCODES(OP)
#undef OP
};

#define OP_SKZ 0x0B
#define OP_SKN 0x0C

static const char *const struct_words[] = {
    "IFZ", "IFNZ", "ELSE", "ENDIF", "DO", "FOREVER", "WHILEZ", "WHILENZ",
    "BREAK", "BREAKZ", "BREAKNZ",
};
int opcode_of(const char *up)
{
    for (int op = 0; op < GP8_NUM_OPCODES; op++)
        if (!strcmp(mnemonic[op], up))
            return op;
    return -1;
}

bool is_struct_word(const char *up)
{
    for (size_t i = 0; i < sizeof struct_words / sizeof struct_words[0]; i++)
        if (!strcmp(struct_words[i], up))
            return true;
    return false;
}
/* ---- instructions ------------------------------------------------------ */

static int instruction(Asm *a, int op, const char *arg, Line *line)
{
    const char *up = mnemonic[op];
    if (length[op] == 2) {
        if (!*arg)
            return asm_fail(a, line, "%s needs an operand", up);
        if (a->skip_op)
            return asm_fail(a, line,
                            "%s skips only the %s opcode; the operand byte would then execute "
                            "as an instruction. Use JZ/JNZ (BZ/BNZ), an IFZ/IFNZ block, or .db "
                            "if this is intentional", a->skip_op, up);
        int64_t v;
        uint8_t data[2] = {(uint8_t)op, 0};
        char what[16];
        snprintf(what, sizeof what, "%s operand", up);
        int st = asm_eval(a, arg, line, &v);
        if (!st)
            st = byte_value(a, v, line, what, &data[1]);
        if (st)
            return st;
        a->skip_op = NULL;
        return emit(a, data, 2, line);
    }
    if (*arg)
        return asm_fail(a, line, "%s takes no operand", up);
    a->skip_op = NULL;
    uint8_t data = (uint8_t)op;
    int st = emit(a, &data, 1, line);
    if (st)
        return st;
    if ((op == OP_SKZ || op == OP_SKN) && a->skipcheck) {
        a->skip_op = up;
        a->skip_line = line;
    }
    return ST_OK;
}
/* ---- statements -------------------------------------------------------- */

/* "name:" at the start of s (not "name:=" or "name::"). */
static bool match_label(const char *s, const char **name, size_t *nlen, const char **end)
{
    const char *p = skip_space(s), *q;
    if (p[0] == '%' && p[1] == '%' && is_alpha_((unsigned char)p[2]))
        q = p + 2;
    else if (p[0] == '.' && is_alpha_((unsigned char)p[1]))
        q = p + 1;
    else if (is_alpha_((unsigned char)p[0]))
        q = p;
    else
        return false;
    for (q++; is_word((unsigned char)*q) || *q == '.'; q++)
        ;
    const char *r = skip_space(q);
    if (*r != ':' || r[1] == '=' || r[1] == ':')
        return false;
    *name = p;
    *nlen = (size_t)(q - p);
    *end = r + 1;
    return true;
}

static bool starts_word_ci(const char *s, const char *w)
{
    size_t n = strlen(w);
    for (size_t i = 0; i < n; i++) {
        char c = s[i];
        if (c >= 'A' && c <= 'Z')
            c += 32;
        if (c != w[i])
            return false;
    }
    return !is_word((unsigned char)s[n]);
}

/* "NAME = expr", "NAME .equ expr" or "NAME .set expr". The name may be
 * shortened so that ".equ" can follow it directly, as with a regex. */
static bool match_assign(const char *s, const char **name, size_t *nlen, char *kind,
                         const char **expr)
{
    const char *p = skip_space(s);
    if (!is_alpha_((unsigned char)*p))
        return false;
    const char *q = p + 1;
    while (is_word((unsigned char)*q) || *q == '.')
        q++;
    for (const char *k = q; k > p; k--) {
        const char *r = skip_space(k);
        if (*r == '=') {
            *kind = '=';
            r++;
        } else if (r[0] == '.' && starts_word_ci(r + 1, "equ")) {
            *kind = 'e';
            r += 4;
        } else if (r[0] == '.' && starts_word_ci(r + 1, "set")) {
            *kind = 's';
            r += 4;
        } else {
            continue;
        }
        *name = p;
        *nlen = (size_t)(k - p);
        *expr = skip_space(r);
        return true;
    }
    return false;
}

int statement(Asm *a, char *text, Line *line)
{
    int st;
    a->stmt_pc = a->pc;
    const char *name, *end, *expr;
    size_t nlen;
    char kind;
    while (match_label(text, &name, &nlen, &end)) {
        if ((st = define(a, sdup(a, name, nlen), a->pc, line, false)))
            return st;
        text = (char *)end;
    }
    if (blank(text))
        return ST_OK;
    if (match_assign(text, &name, &nlen, &kind, &expr)) {
        int64_t v;
        if ((st = asm_eval(a, expr, line, &v)))
            return st;
        return define(a, sdup(a, name, nlen), v, line, kind == 's');
    }
    const char *rest;
    char *op = first_word(a, text, &rest);
    char *arg = strip(a, rest);
    char *up = upper(a, op);
    int opc = opcode_of(up);
    if (opc >= 0)
        return instruction(a, opc, arg, line);
    if (op[0] == '.')
        return directive(a, lower(a, op), arg, line);
    if (is_struct_word(up)) {
        add_listing(a, a->pc, NULL, 0, line);
        return guarded(a, line, NULL, up, arg);
    }
    MapEntry *e = map_get(&a->macros[a->sym_cur], up);
    if (!e)
        e = map_get(a->prev_macros, up);
    if (e) {
        add_listing(a, a->pc, NULL, 0, line);
        return guarded(a, line, e->pval, NULL, arg);
    }
    return asm_fail(a, line, "unknown instruction or macro '%s'", op);
}
