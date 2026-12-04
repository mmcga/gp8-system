/* process.c - the statement loop, conditional assembly and repetition
 * (spec/asm.md sections 1, 8 and 14).
 */
#include "asm_internal.h"

#include <stdlib.h>
#include <string.h>
/* ---- conditional blocks and the statement loop ------------------------- */

typedef struct {
    bool active, taken, parent_active;
    Line *line;
} Cond;

/* The lines up to the matching closer; nested openers count. */
int collect(Asm *a, Line *lines, int n, int i, const char *opener, const char *closer,
                   Line *line, Line **body, int *nbody, int *next)
{
    int depth = 1;
    for (int j = i; j < n; j++) {
        const char *t = lines[j].text;
        char *w = lower(a, first_word(a, sdup(a, t, comment_start(t)), NULL));
        if (!strcmp(w, opener)) {
            depth++;
        } else if (!strcmp(w, closer) && --depth == 0) {
            *body = lines + i;
            *nbody = j - i;
            *next = j + 1;
            return ST_OK;
        }
    }
    return asm_fail(a, line, "%s without %s", opener, closer);
}
int process(Asm *a, Line *lines, int n)
{
    Cond *cond = NULL;
    int ncond = 0, capcond = 0, st = ST_OK;
    int i = 0;
    while (i < n) {
        Line *line = &lines[i++];
        char *text = sdup(a, line->text, comment_start(line->text));
        size_t len = strlen(text);
        while (len && is_space((unsigned char)text[len - 1]))
            text[--len] = 0;
        if (blank(text))
            continue;
        const char *rest;
        char *word = lower(a, first_word(a, text, &rest));
        bool active = ncond == 0 || cond[ncond - 1].active;
        a->stmt_pc = a->pc;

        /* Conditionals are seen even in inactive regions. */
        if (!strcmp(word, ".if") || !strcmp(word, ".ifdef") || !strcmp(word, ".ifndef")) {
            Cond c = {false, true, false, line};
            if (active) {
                bool v;
                if (!strcmp(word, ".if")) {
                    int64_t x;
                    if ((st = asm_eval(a, rest, line, &x)))
                        goto out;
                    v = x != 0;
                } else {
                    v = asm_is_defined(a, strip(a, rest));
                    if (!strcmp(word, ".ifndef"))
                        v = !v;
                }
                c = (Cond){v, v, true, line};
            }
            if (ncond == capcond) {
                capcond = capcond ? capcond * 2 : 8;
                cond = realloc(cond, (size_t)capcond * sizeof *cond);
            }
            cond[ncond++] = c;
            continue;
        }
        if (!strcmp(word, ".elif")) {
            if (!ncond) {
                st = asm_fail(a, line, ".elif without .if");
                goto out;
            }
            Cond *top = &cond[ncond - 1];
            bool take = false;
            if (top->parent_active && !top->taken) {
                int64_t x;
                if ((st = asm_eval(a, rest, line, &x)))
                    goto out;
                take = x != 0;
            }
            if (take)
                top->active = top->taken = true;
            else
                top->active = false;
            continue;
        }
        if (!strcmp(word, ".else")) {
            if (!ncond) {
                st = asm_fail(a, line, ".else without .if");
                goto out;
            }
            Cond *top = &cond[ncond - 1];
            top->active = top->parent_active && !top->taken;
            top->taken = true;
            continue;
        }
        if (!strcmp(word, ".endif")) {
            if (!ncond) {
                st = asm_fail(a, line, ".endif without .if");
                goto out;
            }
            ncond--;
            continue;
        }
        if (!strcmp(word, ".macro")) {
            if ((st = define_macro(a, lines, n, i, rest, line, active, &i)))
                goto out;
            continue;
        }
        if (!strcmp(word, ".func") || !strcmp(word, ".rept")) {
            bool func = word[1] == 'f';
            Line *body;
            int nbody;
            if ((st = collect(a, lines, n, i, word, func ? ".endf" : ".endr", line,
                              &body, &nbody, &i)))
                goto out;
            if (!active)
                continue;
            if (func) {
                if ((st = func_block(a, rest, body, nbody, line)))
                    goto out;
            } else {
                int64_t count;
                if ((st = asm_eval(a, rest, line, &count)))
                    goto out;
                for (int64_t k = 0; k < count; k++)
                    if ((st = process(a, body, nbody)))
                        goto out;
            }
            continue;
        }
        if (!active)
            continue;
        int s = statement(a, text, line);
        if (s == ST_ERR)
            record_error(a, line);
        else if (s != ST_OK) {
            st = s;
            goto out;
        }
    }
    if (ncond)
        st = asm_fail(a, cond[ncond - 1].line, ".if without .endif");
out:
    free(cond);
    return st;
}
