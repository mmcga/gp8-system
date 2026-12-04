/* asm.c - assembler lifecycle and the multi-pass driver
 * (spec/asm.md sections 13 and 14).
 */
#include "asm_internal.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#include <direct.h>
#define getcwd _getcwd
#else
#include <unistd.h>
#endif

/* ---- passes ------------------------------------------------------------ */

static void free_refs(Asm *a)
{
    for (int k = 0; k < a->refs.n; k++) {
        map_free(a->refs.e[k].pval);
        free(a->refs.e[k].pval);
    }
    map_free(&a->refs);
}

static Map empty_map;

static void run_pass(Asm *a, bool have_prev, int number)
{
    /* This pass's arena and maps take the slots of the pass before last. */
    a->arena_cur ^= 1;
    arena_free(asm_arena(a));
    a->sym_cur ^= 1;
    map_free(&a->symbols[a->sym_cur]);
    map_free(&a->macros[a->sym_cur]);
    /* As in the original, a previous pass with no symbols counts as none
     * for everything but the first-pass guess. */
    bool truthy = have_prev && a->symbols[a->sym_cur ^ 1].n > 0;
    a->prev = have_prev ? &a->symbols[a->sym_cur ^ 1] : &empty_map;
    a->prev_macros = truthy ? &a->macros[a->sym_cur ^ 1] : &empty_map;
    a->first_pass = !have_prev;
    a->pass_no = number;
    map_free(&a->setsyms);
    a->have_live = truthy;
    if (truthy)
        compute_live(a);
    free_refs(a);
    map_free(&a->owner);
    a->func = NULL;
    a->funcs_in.n = a->funcs_out.n = 0;
    map_free(&a->once_seen);
    if (truthy) {
        memcpy(a->prev_reserved, a->reserved, sizeof a->reserved);
        a->prev_code_end = a->code_end;
    } else {
        memset(a->prev_reserved, 0, sizeof a->prev_reserved);
        a->prev_code_end = 0;
    }
    map_free(&a->segs);
    a->cur_seg = "code";
    memset(a->reserved, 0, sizeof a->reserved);
    memset(a->ram_used, 0, sizeof a->ram_used);
    free_pools(a);
    a->pool = "main";
    pool_window(a, "main");
    a->bank_next = 2;
    map_free(&a->bank_map);
    a->rbase = 0;
    memset(a->image, 0xFF, (FLASH_TOP + 1) * sizeof *a->image);
    a->image_count = 0;
    a->nlisting = 0;
    buf_free(&a->errors);
    a->nerrors = 0;
    buf_free(&a->warnings);
    a->pc = a->stmt_pc = 0;
    a->scope = "";
    map_free(&a->exp_count);
    a->nstructs = 0;
    a->skip_op = NULL;
    a->skip_line = NULL;
    a->skipcheck = true;
    a->include_depth = 0;
    for (int k = 0; k < a->defines.n; k++)
        map_put(symbols(a), a->defines.e[k].key)->ival = a->defines.e[k].ival;

    int st = a->prelude ? include(a, "prelude.inc", NULL) : ST_OK;
    if (st == ST_OK)
        st = process(a, a->main.lines, a->main.n);
    if (st == ST_ERR)
        record_error(a, NULL);
    map_put(&a->segs, a->cur_seg)->ival = a->pc;
    MapEntry *code = map_get(&a->segs, "code");
    a->code_end = code ? code->ival : a->pc;
    if (a->segs.n > 1)                      /* segment placement must settle too */
        map_put(symbols(a), "__code_end")->ival = a->code_end;
    if (a->nstructs) {
        Structure *s = &a->structs[a->nstructs - 1];
        asm_fail(a, s->line, "%s without matching %s", s->kind,
                 strcmp(s->kind, "DO") ? "ENDIF" : "FOREVER/WHILEZ/WHILENZ");
        record_error(a, NULL);
    }
}

static bool same_symbols(const Map *x, const Map *y)
{
    if (x->n != y->n)
        return false;
    for (int k = 0; k < x->n; k++) {
        MapEntry *e = map_get(y, x->e[k].key);
        if (!e || e->ival != x->e[k].ival)
            return false;
    }
    return true;
}

void asm_init(Asm *a)
{
    memset(a, 0, sizeof *a);
    a->prelude = a->strip = true;
    a->image = malloc((FLASH_TOP + 1) * sizeof *a->image);
}

int asm_file(Asm *a, const char *path)
{
    size_t len;
    char *text = read_file(path, &len);
    if (!text)
        return -1;
    a->main_name = path;
    if (path_exists(path)) {
        char *abs = path_abs(path), *dir = path_dirname(abs);
        a->main_dir = arena_strdup(&a->perm, dir);
        free(abs);
        free(dir);
    } else {
        char cwd[4096];
        a->main_dir = arena_strdup(&a->perm, getcwd(cwd, sizeof cwd) ? cwd : ".");
    }
    a->main = split_lines(a, text, len, path);
    free(text);
    bool settled = false;
    for (int n = 1; n <= MAX_PASSES; n++) {
        run_pass(a, n > 1, n);
        if (n > 1 && same_symbols(&a->symbols[a->sym_cur], &a->symbols[a->sym_cur ^ 1])) {
            settled = true;
            break;
        }
    }
    if (!settled) {
        Buf b = {0};
        buf_printf(&b, "error: addresses did not settle after %d passes (a short/long macro "
                       "choice oscillates; use explicit JR/JP, BZS/BZL ...)\n", MAX_PASSES);
        buf_putn(&b, a->errors.s ? a->errors.s : "", a->errors.n);
        buf_free(&a->errors);
        a->errors = b;
        a->nerrors++;
    }
    return a->nerrors;
}

void asm_free(Asm *a)
{
    free(a->image);
    free(a->listing);
    free(a->structs);
    free(a->main.lines);
    for (int k = 0; k < a->files.n; k++)
        free(((FileLines *)a->files.e[k].pval)->lines);
    map_free(&a->files);
    map_free(&a->uid_map);
    map_free(&a->defines);
    for (int k = 0; k < 2; k++) {
        map_free(&a->symbols[k]);
        map_free(&a->macros[k]);
        arena_free(&a->arenas[k]);
    }
    map_free(&a->setsyms);
    map_free(&a->prev_live);
    free_refs(a);
    map_free(&a->owner);
    free(a->funcs_in.f);
    free(a->funcs_out.f);
    map_free(&a->once_seen);
    free_pools(a);
    map_free(&a->bank_map);
    map_free(&a->segs);
    map_free(&a->exp_count);
    buf_free(&a->errors);
    buf_free(&a->warnings);
    free(a->err_msg);
    arena_free(&a->perm);
}
