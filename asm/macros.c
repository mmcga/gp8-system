/* macros.c - macro definitions and expansion, and the structured control
 * words built on the prelude (spec/asm.md sections 7 and 9).
 */
#include "asm_internal.h"

#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
static bool is_name(const char *s)
{
    if (!is_alpha_((unsigned char)*s))
        return false;
    for (s++; *s; s++)
        if (!is_word((unsigned char)*s))
            return false;
    return true;
}

int define_macro(Asm *a, Line *lines, int n, int i, const char *rest, Line *line,
                        bool active, int *next)
{
    Line *body;
    int nbody;
    int st = collect(a, lines, n, i, ".macro", ".endm", line, &body, &nbody, next);
    if (st || !active)
        return st;
    const char *p = skip_space(rest);
    if (!is_alpha_((unsigned char)*p))
        return asm_fail(a, line, ".macro needs a name");
    const char *q = p + 1;
    while (is_word((unsigned char)*q))
        q++;
    const char *name = upper(a, sdup(a, p, (size_t)(q - p)));
    q = skip_space(q);
    if (*q == ',')
        q++;
    q = skip_space(q);
    if (opcode_of(name) >= 0 || is_struct_word(name))
        return asm_fail(a, line, "macro name '%s' clashes with a built-in", name);
    Macro *m = arena_alloc(asm_arena(a), sizeof *m);
    *m = (Macro){name, NULL, 0, body, nbody};
    if (!blank(q)) {
        char **args;
        int nargs;
        if ((st = split_args(a, q, line, &args, &nargs)))
            return st;
        m->params = arena_alloc(asm_arena(a), (size_t)(nargs ? nargs : 1) * sizeof *m->params);
        for (int k = 0; k < nargs; k++) {
            char *eq = strchr(args[k], '=');
            if (eq) {
                m->params[k].name = strip(a, sdup(a, args[k], (size_t)(eq - args[k])));
                m->params[k].dflt = strip(a, eq + 1);
            } else {
                m->params[k].name = strip(a, args[k]);
                m->params[k].dflt = NULL;
            }
        }
        m->nparams = nargs;
        for (int k = 0; k < nargs; k++)
            if (!is_name(m->params[k].name))
                return asm_fail(a, line, "bad macro parameter name %s",
                                py_repr(a, m->params[k].name, strlen(m->params[k].name), 999));
    }
    map_put(&a->macros[a->sym_cur], name)->pval = m;
    return ST_OK;
}
/* ---- macros and structured control flow -------------------------------- */

static const char *stable_id(Asm *a, Line *line)
{
    const char *key = line_where(a, line);
    MapEntry *u = map_get(&a->uid_map, key);
    if (!u) {
        int64_t base = a->uid_map.n + 1;
        u = map_put(&a->uid_map, key);
        u->ival = base;
    }
    MapEntry *c = map_put(&a->exp_count, key);
    c->ival++;
    if (c->ival == 1)
        return arena_printf(asm_arena(a), "%lld", (long long)u->ival);
    return arena_printf(asm_arena(a), "%lld_%lld", (long long)u->ival, (long long)c->ival);
}

/* '$' in a macro argument means the address of the invocation. */
static char *freeze_dollar(Asm *a, const char *s)
{
    Buf b = {0};
    for (size_t i = 0; s[i];) {
        size_t n = s[i] == '"' ? match_string(s + i) : 0;
        if (s[i] == '\'') {                 /* '(?:\\.|[^\\'])*' */
            size_t j = i + 1;
            for (;;) {
                if (!s[j]) { j = 0; break; }
                if (s[j] == '\'') { j++; break; }
                if (s[j] == '\\') {
                    if (!s[j + 1]) { j = 0; break; }
                    j += 2;
                } else {
                    j++;
                }
            }
            n = j ? j - i : 0;
        }
        if (n) {
            buf_putn(&b, s + i, n);
            i += n;
        } else if (s[i] == '$' && !is_hex((unsigned char)s[i + 1])) {
            buf_printf(&b, "(%lld)", (long long)a->stmt_pc);
            i++;
        } else {
            buf_putc(&b, s[i++]);
        }
    }
    char *r = sdup(a, b.s ? b.s : "", b.n);
    buf_free(&b);
    return r;
}

static char *substitute(Asm *a, const Macro *m, const char **values, const int *order,
                        const char *uid, const char *text)
{
    Buf b = {0};
    for (size_t i = 0; text[i];) {
        if (text[i] != '\\') {
            buf_putc(&b, text[i++]);
            continue;
        }
        const char *s = text + i + 1;
        if (*s == '@') {
            buf_puts(&b, uid);
            i += 2;
            continue;
        }
        if (m->nparams && *s == '{' && is_word((unsigned char)s[1])) {
            size_t k = 1;
            while (is_word((unsigned char)s[k]))
                k++;
            if (s[k] == '}') {
                int hit = -1;
                for (int p = 0; p < m->nparams; p++)
                    if (strlen(m->params[p].name) == k - 1 && !strncmp(m->params[p].name, s + 1, k - 1))
                        hit = p;
                if (hit >= 0)
                    buf_puts(&b, values[hit]);
                else
                    buf_putn(&b, text + i, k + 2);
                i += k + 2;
                continue;
            }
        }
        int hit = -1;
        for (int o = 0; o < m->nparams && hit < 0; o++) {
            const char *pn = m->params[order[o]].name;
            size_t pl = strlen(pn);
            if (!strncmp(s, pn, pl) && !is_word((unsigned char)s[pl]))
                hit = order[o];
        }
        if (hit >= 0) {
            buf_puts(&b, values[hit]);
            i += 1 + strlen(m->params[hit].name);
        } else {
            buf_putc(&b, text[i++]);
        }
    }
    /* %%label -> __NAME_uid_label */
    Buf c = {0};
    for (size_t i = 0; i < b.n;) {
        if (b.s[i] == '%' && b.s[i + 1] == '%' && is_word((unsigned char)b.s[i + 2])) {
            size_t k = i + 2;
            while (is_word((unsigned char)b.s[k]))
                k++;
            buf_printf(&c, "__%s_%s_%.*s", m->name, uid, (int)(k - i - 2), b.s + i + 2);
            i = k;
        } else {
            buf_putc(&c, b.s[i++]);
        }
    }
    char *r = sdup(a, c.s ? c.s : "", c.n);
    buf_free(&b);
    buf_free(&c);
    return r;
}

static int expand(Asm *a, const Macro *m, const char *argtext, Line *line)
{
    char **args = NULL;
    int nargs = 0, st;
    if (!blank(argtext) && (st = split_args(a, argtext, line, &args, &nargs)))
        return st;
    for (int k = 0; k < nargs; k++)
        args[k] = freeze_dollar(a, args[k]);
    if (nargs > m->nparams)
        return asm_fail(a, line, "macro %s takes at most %d argument(s), got %d",
                        m->name, m->nparams, nargs);
    const char **values = arena_alloc(asm_arena(a), (size_t)(m->nparams + 1) * sizeof *values);
    for (int k = 0; k < m->nparams; k++) {
        if (k < nargs && *args[k])
            values[k] = args[k];
        else if (m->params[k].dflt)
            values[k] = m->params[k].dflt;
        else
            return asm_fail(a, line, "macro %s: missing argument '%s'", m->name, m->params[k].name);
    }
    const char *uid = stable_id(a, line);
    /* Longer parameter names are tried first (a stable sort by length). */
    int *order = arena_alloc(asm_arena(a), (size_t)(m->nparams + 1) * sizeof *order);
    for (int k = 0; k < m->nparams; k++)
        order[k] = k;
    for (int k = 1; k < m->nparams; k++)
        for (int j = k; j > 0 && strlen(m->params[order[j]].name) >
                                 strlen(m->params[order[j - 1]].name); j--) {
            int t = order[j];
            order[j] = order[j - 1];
            order[j - 1] = t;
        }
    Line *body = arena_alloc(asm_arena(a), (size_t)(m->nbody + 1) * sizeof *body);
    for (int k = 0; k < m->nbody; k++)
        body[k] = (Line){substitute(a, m, values, order, uid, m->body[k].text),
                         m->body[k].file, m->body[k].lineno, line};
    if (line_depth(line) > 60)
        return asm_fail(a, line, "macro recursion too deep");
    st = process(a, body, m->nbody);
    return st == ST_EXITM ? ST_OK : st;
}

static int synth(Asm *a, Line *line, int n, ...)
{
    Line *lines = arena_alloc(asm_arena(a), (size_t)n * sizeof *lines);
    va_list ap;
    va_start(ap, n);
    for (int k = 0; k < n; k++)
        lines[k] = (Line){va_arg(ap, char *), line->file, line->lineno, line};
    va_end(ap);
    return process(a, lines, n);
}

static int structured(Asm *a, const char *word, const char *arg, Line *line)
{
    if (*arg)
        return asm_fail(a, line, "%s takes no operand", word);
    Arena *ar = asm_arena(a);
    if (!strcmp(word, "IFZ") || !strcmp(word, "IFNZ")) {
        const char *n = stable_id(a, line);
        if (a->nstructs == a->capstructs) {
            a->capstructs = a->capstructs ? a->capstructs * 2 : 16;
            a->structs = realloc(a->structs, (size_t)a->capstructs * sizeof *a->structs);
        }
        a->structs[a->nstructs++] = (Structure){word[2] == 'Z' ? "IFZ" : "IFNZ", n, line, false};
        /* IFZ runs the block when X = 0: branch away when X != 0. */
        return synth(a, line, 1, arena_printf(ar, "%s __if%s_else",
                                              word[2] == 'Z' ? "BNZ" : "BZ", n));
    }
    if (!strcmp(word, "ELSE")) {
        Structure *top = a->nstructs ? &a->structs[a->nstructs - 1] : NULL;
        if (!top || strcmp(top->kind, "DO") == 0 || top->had_else)
            return asm_fail(a, line, "ELSE without IFZ/IFNZ");
        top->had_else = true;
        return synth(a, line, 2, arena_printf(ar, "J __if%s_end", top->id),
                     arena_printf(ar, "__if%s_else:", top->id));
    }
    if (!strcmp(word, "ENDIF")) {
        Structure *top = a->nstructs ? &a->structs[a->nstructs - 1] : NULL;
        if (!top || !strcmp(top->kind, "DO"))
            return asm_fail(a, line, "ENDIF without IFZ/IFNZ");
        Structure s = a->structs[--a->nstructs];
        return synth(a, line, 1, arena_printf(ar, "__if%s_%s:", s.id, s.had_else ? "end" : "else"));
    }
    if (!strcmp(word, "DO")) {
        const char *n = stable_id(a, line);
        if (a->nstructs == a->capstructs) {
            a->capstructs = a->capstructs ? a->capstructs * 2 : 16;
            a->structs = realloc(a->structs, (size_t)a->capstructs * sizeof *a->structs);
        }
        a->structs[a->nstructs++] = (Structure){"DO", n, line, false};
        return synth(a, line, 1, arena_printf(ar, "__do%s_top:", n));
    }
    if (!strcmp(word, "FOREVER") || !strcmp(word, "WHILEZ") || !strcmp(word, "WHILENZ")) {
        if (!a->nstructs || strcmp(a->structs[a->nstructs - 1].kind, "DO"))
            return asm_fail(a, line, "%s without DO", word);
        Structure s = a->structs[--a->nstructs];
        const char *jump = word[0] == 'F' ? "J" : word[5] == 'Z' ? "BZ" : "BNZ";
        return synth(a, line, 2, arena_printf(ar, "%s __do%s_top", jump, s.id),
                     arena_printf(ar, "__do%s_end:", s.id));
    }
    /* BREAK, BREAKZ, BREAKNZ */
    const Structure *loop = NULL;
    for (int k = a->nstructs - 1; k >= 0 && !loop; k--)
        if (!strcmp(a->structs[k].kind, "DO"))
            loop = &a->structs[k];
    if (!loop)
        return asm_fail(a, line, "%s outside DO loop", word);
    const char *jump = word[5] == 0 ? "J" : word[5] == 'Z' ? "BZ" : "BNZ";
    return synth(a, line, 1, arena_printf(ar, "%s __do%s_end", jump, loop->id));
}

/* Run a multi-statement expansion; enforce the SKZ/SKN rule. */
int guarded(Asm *a, Line *line, const Macro *m, const char *word, const char *arg)
{
    const char *pending = a->skip_op;
    Line *pending_line = a->skip_line;
    a->skip_op = NULL;
    int64_t start = a->pc;
    int st = m ? expand(a, m, arg, line) : structured(a, word, arg, line);
    if (st)
        return st;
    if (pending && a->pc - start > 1)
        return asm_fail(a, line,
                        "%s at %s skips only ONE byte but the next statement is %lld bytes; "
                        "use JZ/JNZ (BZ/BNZ macros) or IFZ/IFNZ blocks",
                        pending, line_where(a, pending_line), (long long)(a->pc - start));
    return ST_OK;
}
