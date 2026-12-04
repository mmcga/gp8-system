/* symbols.c - symbols, scope and symbol references (spec/asm.md section 2).
 */
#include "asm_internal.h"

#include <stdlib.h>
#include <string.h>
/* ---- symbols ----------------------------------------------------------- */

Map *symbols(Asm *a)
{
    return &a->symbols[a->sym_cur];
}

static const char *qualify(Asm *a, const char *name)
{
    if (name[0] == '.')
        return arena_printf(asm_arena(a), "%s%s", a->scope, name);
    return name;
}

Map *ref_set(Asm *a, const char *block)
{
    MapEntry *e = map_put(&a->refs, block);
    if (!e->pval)
        e->pval = calloc(1, sizeof(Map));
    return e->pval;
}

int asm_lookup(Asm *a, const char *name, Line *line, int64_t *value)
{
    const char *q = qualify(a, name);
    map_put(ref_set(a, a->func ? a->func : ""), q);    /* for .func stripping */
    MapEntry *e = map_get(symbols(a), q);
    if (!e)
        e = map_get(a->prev, q);
    if (e) {
        *value = e->ival;
        return ST_OK;
    }
    if (a->first_pass) {
        *value = a->stmt_pc;                /* optimistic guess: "near here" */
        return ST_OK;
    }
    return asm_fail(a, line, "undefined symbol '%s'", q);
}

bool asm_is_defined(Asm *a, const char *name)
{
    return map_has(symbols(a), qualify(a, name));
}

int define(Asm *a, const char *name, int64_t value, Line *line, bool redefinable)
{
    const char *q = qualify(a, name);
    if (opcode_of(upper(a, q)) >= 0)
        return asm_fail(a, line, "'%s' is an instruction name", q);
    MapEntry *e = map_get(symbols(a), q);
    if (e) {
        if (redefinable && map_has(&a->setsyms, q)) {
            e->ival = value;
            return ST_OK;
        }
        return asm_fail(a, line, "symbol '%s' already defined", q);
    }
    if (redefinable)
        map_put(&a->setsyms, q);
    map_put(symbols(a), q)->ival = value;
    if (a->func && !map_has(&a->owner, q))
        map_put(&a->owner, q)->pval = (void *)a->func;
    if (name[0] != '.' && strncmp(name, "__", 2))
        a->scope = sdup(a, name, strlen(name));
    return ST_OK;
}
