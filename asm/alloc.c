/* alloc.c - .func blocks, liveness, scratch RAM and RAM banks
 * (spec/asm.md sections 10 and 11).
 */
#include "asm_internal.h"

#include <stdlib.h>
#include <string.h>
/* ---- .func blocks ------------------------------------------------------ */

static void add_func(FuncList *l, const char *name, int64_t addr)
{
    if (l->n == l->cap) {
        l->cap = l->cap ? l->cap * 2 : 64;
        l->f = realloc(l->f, (size_t)l->cap * sizeof *l->f);
    }
    l->f[l->n++] = (FuncRef){name, addr};
}

int func_block(Asm *a, const char *rest, Line *body, int nbody, Line *line)
{
    const char *names[64];
    int nnames = 0;
    for (const char *p = rest; *p && nnames < 64;) {
        const char *e = strchr(p, ',');
        size_t len = e ? (size_t)(e - p) : strlen(p);
        char *nm = strip(a, sdup(a, p, len));
        if (*nm)
            names[nnames++] = nm;
        p += len + (e ? 1 : 0);
        if (!e)
            break;
    }
    if (!nnames)
        return asm_fail(a, line, ".func needs a name");
    if (a->func)
        return asm_fail(a, line, ".func blocks cannot be nested");
    bool keep = !a->strip || !a->have_live || map_has(&a->prev_live, names[0]);
    if (!keep) {
        add_func(&a->funcs_out, names[0], 0);
        return ST_OK;
    }
    add_func(&a->funcs_in, names[0], a->pc);
    for (int k = 0; k < nnames; k++)
        map_put(&a->owner, names[k])->pval = (void *)names[0];
    a->func = names[0];
    a->stmt_pc = a->pc;
    bool placed = false;                    /* does the body define the label? */
    size_t len0 = strlen(names[0]);
    for (int k = 0; k < nbody && !placed; k++) {
        const char *t = skip_space(body[k].text);
        if (!strncmp(t, names[0], len0) && *skip_space(t + len0) == ':')
            placed = true;
    }
    int st = placed ? ST_OK : define(a, names[0], a->pc, line, false);
    if (st == ST_OK)
        st = process(a, body, nbody);
    a->func = NULL;
    return st;
}

void compute_live(Asm *a)
{
    map_free(&a->prev_live);
    MapEntry *top = map_get(&a->refs, "");
    int cap = 64, n = 0;
    const char **todo = malloc((size_t)cap * sizeof *todo);
    if (top) {
        Map *m = top->pval;
        for (int k = 0; k < m->n; k++) {
            if (n == cap)
                todo = realloc(todo, (size_t)(cap *= 2) * sizeof *todo);
            todo[n++] = m->e[k].key;
        }
    }
    while (n) {
        MapEntry *o = map_get(&a->owner, todo[--n]);
        if (!o || map_has(&a->prev_live, o->pval))
            continue;
        map_put(&a->prev_live, o->pval);
        MapEntry *r = map_get(&a->refs, o->pval);
        if (!r)
            continue;
        Map *m = r->pval;
        for (int k = 0; k < m->n; k++) {
            if (n == cap)
                todo = realloc(todo, (size_t)(cap *= 2) * sizeof *todo);
            todo[n++] = m->e[k].key;
        }
    }
    free(todo);
}

/* ---- RAM and banks ----------------------------------------------------- */

bool *pool_window(Asm *a, const char *pool)
{
    MapEntry *e = map_put(&a->pool_used, pool);
    if (!e->pval)
        e->pval = calloc(256, sizeof(bool));
    return e->pval;
}

static int fit(const bool *blocked, int64_t lo, int64_t hi, int64_t size)
{
    for (int64_t at = lo; at + size <= hi; at++) {
        bool free_run = true;
        for (int64_t k = 0; k < size && free_run; k++)
            if (blocked[at + k])
                free_run = false;
        if (free_run)
            return (int)at;
    }
    return -1;
}

int alloc_ram(Asm *a, int64_t size, Line *line, const char *what, bool common, int64_t *out)
{
    bool *window = pool_window(a, a->pool);
    bool blocked[256];
    for (int k = 0; k < 256; k++)
        blocked[k] = (k < 0x80 && a->ram_used[k]) || window[k] || a->reserved[k] ||
                     a->prev_reserved[k];
    int at;
    if (common) {
        if ((at = fit(blocked, 0, 0x80, size)) < 0)
            return asm_fail(a, line, "common RAM ($00-$7F) exhausted by .cvar %s", what);
    } else if (strcmp(a->pool, "main")) {
        /* A named pool is its bank's window: a .var there that fell into
           the common area would be shared with every bank. */
        at = a->rbase >= 0x80 ? fit(blocked, a->rbase, 0x100, size) : -1;
        if (at < 0)
            at = fit(blocked, 0x80, 0x100, size);
        if (at < 0)
            return asm_fail(a, line, "the window of pool %s ($80-$FF) is full at .var %s",
                            a->pool, what);
    } else {
        at = a->rbase ? fit(blocked, a->rbase, 0x100, size) : -1;
        if (at < 0)
            at = fit(blocked, 0x80, 0x100, size);
        if (at < 0)
            at = fit(blocked, 0, 0x100, size);
        if (at < 0)
            return asm_fail(a, line, "scratch RAM exhausted by .var %s", what);
    }
    for (int64_t k = at; k < at + size; k++) {
        a->ram_used[k] = true;
        if (k >= 0x80)
            window[k] = true;
    }
    *out = at;
    return ST_OK;
}

int take_banks(Asm *a, int64_t n, Line *line, const char *what, int64_t *first)
{
    *first = a->bank_next;
    if (n < 1 || *first + n > 64)
        return asm_fail(a, line, "out of RAM banks (%s wants %lld, %d left)", what,
                        (long long)n, 64 - a->bank_next);
    a->bank_next += (int)n;
    MapEntry *e = map_put(&a->bank_map, what);
    e->ival = *first;
    e->pval = (void *)(intptr_t)n;
    return ST_OK;
}
void free_pools(Asm *a)
{
    for (int k = 0; k < a->pool_used.n; k++)
        free(a->pool_used.e[k].pval);
    map_free(&a->pool_used);
}
