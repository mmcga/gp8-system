/* directives.c - assembler directives (spec/asm.md section 6).
 */
#include "asm_internal.h"

#include <stdlib.h>
#include <string.h>
/* ---- directives -------------------------------------------------------- */

static int string_arg(Asm *a, const char *arg, Line *line, Buf *out)
{
    char *s = strip(a, arg);
    size_t n = strlen(s);
    if (n >= 2 && s[0] == '"' && s[n - 1] == '"')
        return asm_unescape(a, s + 1, n - 2, line, out);
    return asm_fail(a, line, "expected a quoted string");
}

/* A .error/.warning/.assert message: a quoted string or the bare text. */
static int message(Asm *a, const char *arg, Line *line, char **out)
{
    char *s = strip(a, arg);
    if (s[0] != '"') {
        *out = s;
        return ST_OK;
    }
    Buf raw = {0}, text = {0};
    int st = string_arg(a, s, line, &raw);
    for (size_t k = 0; k < raw.n; k++) {     /* Latin-1 to UTF-8 */
        uint8_t c = (uint8_t)raw.s[k];
        if (c < 0x80) {
            buf_putc(&text, (char)c);
        } else {
            buf_putc(&text, (char)(0xC0 | c >> 6));
            buf_putc(&text, (char)(0x80 | (c & 0x3F)));
        }
    }
    *out = sdup(a, text.s ? text.s : "", text.n);
    buf_free(&raw);
    buf_free(&text);
    return st;
}

static int eval_arg(Asm *a, char **args, int nargs, int k, int64_t dflt, Line *line, int64_t *v)
{
    if (k >= nargs) {
        *v = dflt;
        return ST_OK;
    }
    return asm_eval(a, args[k], line, v);
}

static int emit_fill(Asm *a, int64_t count, uint8_t value, Line *line)
{
    if (count < 0)
        count = 0;
    if (count > FLASH_TOP + 2)
        count = FLASH_TOP + 2;              /* past the end faults anyway */
    uint8_t *data = malloc((size_t)count + 1);
    memset(data, value, (size_t)count);
    int st = emit(a, data, (int)count, line);
    free(data);
    return st;
}

int directive(Asm *a, const char *d, const char *arg, Line *line)
{
    char **args;
    int nargs, st;
    int64_t v, w;
#define IS(x) (!strcmp(d, x))
    if (!IS(".equ") && !IS(".set")) {
        if (IS(".db") || IS(".byte") || IS(".dw") || IS(".word") || IS(".ascii") ||
                IS(".asciz") || IS(".org") || IS(".fill") || IS(".align") || IS(".incbin"))
            a->skip_op = NULL;
    }
    if (IS(".org")) {
        if ((st = asm_eval(a, arg, line, &v)))
            return st;
        if (v < 0 || v > FLASH_TOP)
            return asm_fail(a, line, ".org outside the flash");
        a->pc = v;
        return ST_OK;
    }
    if (IS(".db") || IS(".byte")) {
        if ((st = split_args(a, arg, line, &args, &nargs)))
            return st;
        Buf out = {0};
        for (int k = 0; k < nargs && !st; k++) {
            if (args[k][0] == '"') {
                st = string_arg(a, args[k], line, &out);
            } else if (!(st = asm_eval(a, args[k], line, &v))) {
                uint8_t b = 0;
                if (!(st = byte_value(a, v, line, "value", &b)))
                    buf_putc(&out, (char)b);
            }
        }
        if (!st)
            st = emit(a, (uint8_t *)out.s, (int)out.n, line);
        buf_free(&out);
        return st;
    }
    if (IS(".dw") || IS(".word")) {
        if ((st = split_args(a, arg, line, &args, &nargs)))
            return st;
        uint8_t *out = arena_alloc(asm_arena(a), (size_t)nargs * 2 + 1);
        for (int k = 0; k < nargs; k++) {
            if ((st = asm_eval(a, args[k], line, &v)))
                return st;
            if (v < -32768 || v > 0xFFFF)
                return asm_fail(a, line, "word value out of range");
            out[2 * k] = (uint8_t)v;
            out[2 * k + 1] = (uint8_t)((uint64_t)v >> 8);
        }
        return emit(a, out, nargs * 2, line);
    }
    if (IS(".ascii") || IS(".asciz")) {
        Buf out = {0};
        if (!(st = string_arg(a, arg, line, &out))) {
            if (d[5] == 'z')
                buf_putc(&out, 0);
            st = emit(a, (uint8_t *)out.s, (int)out.n, line);
        }
        buf_free(&out);
        return st;
    }
    if (IS(".fill") || IS(".align")) {
        if ((st = split_args(a, arg, line, &args, &nargs)))
            return st;
        if (!nargs)
            return asm_fail(a, line, "%s needs an argument", d);
        uint8_t fill = 0;
        if ((st = asm_eval(a, args[0], line, &v)))
            return st;
        if (nargs > 1 && ((st = asm_eval(a, args[1], line, &w)) ||
                          (st = byte_value(a, w, line, "value", &fill))))
            return st;
        if (IS(".fill"))
            return emit_fill(a, v, fill, line);
        if (v <= 0)
            return asm_fail(a, line, "bad alignment");
        int64_t pad = ((-a->pc) % v + v) % v;
        return pad ? emit_fill(a, pad, fill, line) : ST_OK;
    }
    if (IS(".equ") || IS(".set")) {
        if ((st = split_args(a, arg, line, &args, &nargs)))
            return st;
        if (nargs != 2)
            return asm_fail(a, line, "%s needs NAME, value", d);
        if ((st = asm_eval(a, args[1], line, &v)))
            return st;
        return define(a, args[0], v, line, IS(".set"));
    }
    if (IS(".var") || IS(".cvar")) {
        if ((st = split_args(a, arg, line, &args, &nargs)))
            return st;
        if (!nargs)
            return asm_fail(a, line, "%s needs a name", d);
        if ((st = eval_arg(a, args, nargs, 1, 1, line, &v)) ||
                (st = alloc_ram(a, v, line, args[0], IS(".cvar"), &w)))
            return st;
        return define(a, args[0], w, line, false);
    }
    if (IS(".reserve")) {
        if ((st = split_args(a, arg, line, &args, &nargs)))
            return st;
        if (!nargs)
            return asm_fail(a, line, ".reserve needs a start");
        if ((st = asm_eval(a, args[0], line, &v)) ||
                (st = eval_arg(a, args, nargs, 1, 1, line, &w)))
            return st;
        if (v < 0 || v + w > 0x100)
            return asm_fail(a, line, ".reserve outside scratch RAM");
        bool clash = false;
        for (int64_t k = v; k < v + w; k++) {
            a->reserved[k] = true;          /* kept even on a clash, so the next */
            clash |= a->ram_used[k];        /* pass allocates around it */
        }
        if (clash)
            return asm_fail(a, line, ".reserve overlaps RAM already given to .var");
        return ST_OK;
    }
    if (IS(".import")) {
        char *name = strip(a, arg);
        size_t n = strlen(name);
        while (n && name[n - 1] == '"')
            name[--n] = 0;
        while (*name == '"')
            name++;
        if (!path_ext(name))
            name = arena_printf(asm_arena(a), "%s.asm", name);
        return include(a, name, line);
    }
    if (IS(".seg")) {
        if ((st = split_args(a, arg, line, &args, &nargs)))
            return st;
        if (!nargs)
            return asm_fail(a, line, ".seg needs a name");
        char *name = lower(a, args[0]);
        map_put(&a->segs, a->cur_seg)->ival = a->pc;
        if (!map_has(&a->segs, name)) {
            if (nargs > 1) {
                if ((st = asm_eval(a, args[1], line, &v)))
                    return st;
            } else {
                v = (a->prev_code_end + 255) & ~(int64_t)255;
            }
            map_put(&a->segs, name)->ival = v;
        }
        a->cur_seg = name;
        a->pc = map_get(&a->segs, name)->ival;
        return ST_OK;
    }
    if (IS(".pool")) {
        char *name = strip(a, arg);
        if (!*name)
            name = "main";
        a->pool = lower(a, name);
        char *sym = arena_printf(asm_arena(a), "BANK_%s", name);
        if (strcmp(a->pool, "main") && !map_has(symbols(a), sym)) {
            if ((st = take_banks(a, 1, line, name, &v)))
                return st;
            return define(a, sym, v, line, false);
        }
        return ST_OK;
    }
    if (IS(".banks")) {
        if ((st = split_args(a, arg, line, &args, &nargs)))
            return st;
        if (!nargs)
            return asm_fail(a, line, ".banks needs a name");
        if ((st = eval_arg(a, args, nargs, 1, 1, line, &v)) ||
                (st = take_banks(a, v, line, args[0], &w)))
            return st;
        return define(a, args[0], w, line, false);
    }
    if (IS(".once")) {
        char *key = path_abs(line->file);
        bool seen = map_has(&a->once_seen, key);
        map_put(&a->once_seen, key);
        free(key);
        return seen ? ST_STOPFILE : ST_OK;
    }
    if (IS(".keep")) {
        Map *top = ref_set(a, "");
        for (const char *p = arg;;) {
            const char *e = strchr(p, ',');
            size_t len = e ? (size_t)(e - p) : strlen(p);
            map_put(top, strip(a, sdup(a, p, len)));
            if (!e)
                break;
            p = e + 1;
        }
        return ST_OK;
    }
    if (IS(".func") || IS(".endf"))
        return asm_fail(a, line, "%s without matching %s", d, IS(".func") ? ".endf" : ".func");
    if (IS(".rorg")) {
        if ((st = asm_eval(a, arg, line, &v)))
            return st;
        if (v < 0 || v > 0xFF)
            return asm_fail(a, line, ".rorg outside scratch RAM");
        a->rbase = v;
        return ST_OK;
    }
    if (IS(".include")) {
        Buf out = {0};
        st = string_arg(a, arg, line, &out);
        size_t n = out.n;
        buf_free(&out);
        if (st)
            return st;
        char *s = strip(a, arg);
        if (!n)
            return asm_fail(a, line, "cannot find file ''");
        return include(a, sdup(a, s + 1, strlen(s) - 2), line);
    }
    if (IS(".incbin")) {
        char *name = strip(a, arg);
        size_t n = strlen(name);
        while (n && name[n - 1] == '"')
            name[--n] = 0;
        while (*name == '"')
            name++;
        const char *path;
        if ((st = find_file(a, name, line, &path)))
            return st;
        size_t len;
        char *data = read_file(path, &len);
        if (!data)
            return asm_fail(a, line, "cannot read file '%s'", path);
        st = emit(a, (uint8_t *)data, (int)len, line);
        free(data);
        return st;
    }
    if (IS(".error") || IS(".warning")) {
        char *msg;
        if ((st = message(a, arg, line, &msg)))
            return st;
        if (IS(".error"))
            return asm_fail(a, line, "%s", msg);
        buf_printf(&a->warnings, "%s: warning: %s\n", line_where(a, line), msg);
        return ST_OK;
    }
    if (IS(".assert")) {
        if ((st = split_args(a, arg, line, &args, &nargs)))
            return st;
        if (!nargs)
            return asm_fail(a, line, "missing expression");
        if ((st = asm_eval(a, args[0], line, &v)))
            return st;
        if (v)
            return ST_OK;
        if (nargs > 1) {
            char *msg;
            if ((st = message(a, args[1], line, &msg)))
                return st;
            return asm_fail(a, line, "%s", msg);
        }
        return asm_fail(a, line, "assertion failed: %s", args[0]);
    }
    if (IS(".exitm"))
        return ST_EXITM;
    if (IS(".end"))
        return ST_END;
    if (IS(".skipcheck")) {
        char *s = lower(a, strip(a, arg));
        a->skipcheck = strcmp(s, "off") && strcmp(s, "0") && strcmp(s, "no");
        return ST_OK;
    }
    if (IS(".endm") || IS(".endr"))
        return asm_fail(a, line, "%s without opener", d);
    return asm_fail(a, line, "unknown directive %s", d);
#undef IS
}
