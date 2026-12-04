/* files.c - include search and the file cache (spec/asm.md section 13).
 */
#include "asm_internal.h"

#include <stdlib.h>
#include <string.h>
/* ---- files ------------------------------------------------------------- */

int find_file(Asm *a, const char *name, Line *line, const char **found)
{
    char *cands[64];
    int n = 0;
    if (line) {
        char *abs = path_abs(line->file), *dir = path_dirname(abs);
        cands[n++] = path_join(dir, name);
        free(abs);
        free(dir);
    }
    cands[n++] = path_join(a->main_dir, name);
    for (int k = 0; k < a->nincs && n < 63; k++)
        cands[n++] = path_join(a->incs[k], name);
    if (a->libdir)
        cands[n++] = path_join(a->libdir, name);
    *found = NULL;
    for (int k = 0; k < n; k++) {
        if (!*found && is_file(cands[k]))
            *found = arena_strdup(&a->perm, cands[k]);
        free(cands[k]);
    }
    if (!*found)
        return asm_fail(a, line, "cannot find file '%s'", name);
    return ST_OK;
}

static FileLines *load_lines(Asm *a, const char *path)
{
    MapEntry *e = map_get(&a->files, path);
    if (e)
        return e->pval;
    size_t len;
    char *text = read_file(path, &len);
    if (!text)
        return NULL;
    FileLines *fl = arena_alloc(&a->perm, sizeof *fl);
    *fl = split_lines(a, text, len, path);
    free(text);
    map_put(&a->files, path)->pval = fl;
    return fl;
}

int include(Asm *a, const char *name, Line *line)
{
    const char *path;
    int st = find_file(a, name, line, &path);
    if (st)
        return st;
    if (a->include_depth > 20)
        return asm_fail(a, line, "includes nested too deeply");
    FileLines *fl = load_lines(a, path);
    if (!fl)
        return asm_fail(a, line, "cannot read file '%s'", path);
    a->include_depth++;
    st = process(a, fl->lines, fl->n);
    a->include_depth--;
    return st == ST_STOPFILE ? ST_OK : st;
}
