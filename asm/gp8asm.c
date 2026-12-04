/* gp8asm.c - command line for the GP-8 assembler.
 *
 *     gp8asm prog.asm [-o prog.bin] [-l prog.lst] [--hex prog.hex] [--full]
 *            [-I dir]... [-D NAME[=value]]... [--no-strip] [--no-prelude]
 *
 * The standard macro prelude (prelude.inc) and library packages are looked
 * up in the -I directories, then in the library directory: $GP8_LIB, or
 * ../lib next to this program.
 */
#include "asm.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#include <windows.h>
#endif

static const char *usage =
    "usage: gp8asm SOURCE [-o OUT] [-l LISTING] [--hex HEX] [--full]\n"
    "              [-I DIR]... [-D NAME[=VALUE]]... [--no-strip] [--no-prelude]\n"
    "\n"
    "  -o, --output FILE   binary output (default: SOURCE with .bin)\n"
    "  -l, --listing FILE  write a listing\n"
    "  --hex FILE          write Intel HEX\n"
    "  --full              write a full 64KiB image (the whole 512KiB flash when\n"
    "                      the program has data at $10000 and up; unused bytes FF)\n"
    "  -I DIR              add an include directory\n"
    "  -D NAME[=VALUE]     define a symbol (default value 1)\n"
    "  --no-strip          keep every .func block even if unreferenced\n"
    "  --no-prelude        do not include prelude.inc automatically\n";

static char *library_dir(const char *argv0)
{
    const char *env = getenv("GP8_LIB");
    if (env && *env) {
        char *d = malloc(strlen(env) + 1);
        return strcpy(d, env);
    }
    char exe[4096];
#ifdef _WIN32
    DWORD n = GetModuleFileNameA(NULL, exe, sizeof exe);
    if (n == 0 || n >= sizeof exe)
        snprintf(exe, sizeof exe, "%s", argv0);
#else
    snprintf(exe, sizeof exe, "%s", argv0);
#endif
    char *abs = path_abs(exe), *dir = path_dirname(abs), *parent = path_dirname(dir);
    char *lib = path_join(parent, "lib");
    free(abs);
    free(dir);
    free(parent);
    return lib;
}

static bool write_file(const char *path, const char *mode, const void *data, size_t len)
{
    FILE *f = fopen(path, mode);
    if (!f)
        return false;
    bool ok = fwrite(data, 1, len, f) == len;
    return fclose(f) == 0 && ok;
}

static int cmp_str(const void *x, const void *y)
{
    return strcmp(*(const char *const *)x, *(const char *const *)y);
}

/* "--name VALUE", "--name=VALUE" or "-x VALUE". */
static bool option(int argc, char **argv, int *i, const char *name, const char *short_name,
                   const char **value)
{
    const char *s = argv[*i];
    size_t n = strlen(name);
    if (!strncmp(s, name, n) && s[n] == '=') {
        *value = s + n + 1;
        return true;
    }
    if (strcmp(s, name) && (!short_name || strcmp(s, short_name)))
        return false;
    if (*i + 1 >= argc) {
        fprintf(stderr, "gp8asm: %s needs a value\n", s);
        exit(2);
    }
    *value = argv[++*i];
    return true;
}

int main(int argc, char **argv)
{
    const char *source = NULL, *output = NULL, *listing = NULL, *hex = NULL;
    bool full = false;
    Asm a;
    asm_init(&a);
    a.incs = malloc((size_t)argc * sizeof *a.incs);

    for (int i = 1; i < argc; i++) {
        const char *s = argv[i], *v = NULL;
        if (!strcmp(s, "-h") || !strcmp(s, "--help")) {
            fputs(usage, stdout);
            return 0;
        } else if (option(argc, argv, &i, "--output", "-o", &v)) {
            output = v;
        } else if (option(argc, argv, &i, "--listing", "-l", &v)) {
            listing = v;
        } else if (option(argc, argv, &i, "--hex", NULL, &v)) {
            hex = v;
        } else if (!strcmp(s, "--full")) {
            full = true;
        } else if (!strcmp(s, "--no-strip")) {
            a.strip = false;
        } else if (!strcmp(s, "--no-prelude")) {
            a.prelude = false;
        } else if (!strncmp(s, "-I", 2)) {
            if (!s[2] && i + 1 >= argc) {
                fputs("gp8asm: -I needs a directory\n", stderr);
                return 2;
            }
            a.incs[a.nincs++] = s[2] ? s + 2 : argv[++i];
        } else if (!strncmp(s, "-D", 2)) {
            if (!s[2] && i + 1 >= argc) {
                fputs("gp8asm: -D needs NAME[=VALUE]\n", stderr);
                return 2;
            }
            const char *def = s[2] ? s + 2 : argv[++i], *eq = strchr(def, '=');
            char name[256];
            size_t n = eq ? (size_t)(eq - def) : strlen(def);
            snprintf(name, sizeof name, "%.*s", (int)n, def);
            int64_t value = 1;
            if (eq && eq[1] && asm_parse_number(&a, eq + 1, strlen(eq + 1), NULL, &value)) {
                fprintf(stderr, "gp8asm: bad value in -D %s\n", def);
                return 2;
            }
            map_put(&a.defines, name)->ival = value;
        } else if (s[0] == '-' && s[1]) {
            fprintf(stderr, "gp8asm: unknown option %s\n%s", s, usage);
            return 2;
        } else if (!source) {
            source = s;
        } else {
            fprintf(stderr, "gp8asm: unexpected argument %s\n", s);
            return 2;
        }
    }
    if (!source) {
        fputs(usage, stderr);
        return 2;
    }
    a.libdir = library_dir(argv[0]);

    int errors = asm_file(&a, source);
    if (errors < 0) {
        fprintf(stderr, "[Errno 2] No such file or directory: '%s'\n", source);
        return 1;
    }
    if (errors) {
        fputs(a.errors.s, stderr);
        fprintf(stderr, "%d error(s)\n", errors);
        return 1;
    }
    if (a.warnings.n)
        fputs(a.warnings.s, stderr);

    char *out = NULL;
    if (output) {
        out = malloc(strlen(output) + 1);
        strcpy(out, output);
    } else {
        const char *ext = path_ext(source);
        size_t n = ext ? (size_t)(ext - source) : strlen(source);
        out = malloc(n + 5);
        snprintf(out, n + 5, "%.*s.bin", (int)n, source);
    }
    uint8_t *data;
    size_t len;
    asm_binary(&a, full, &data, &len);
    if (!write_file(out, "wb", data, len)) {
        fprintf(stderr, "gp8asm: cannot write %s\n", out);
        return 1;
    }
    free(data);
    if (listing) {
        Buf b = {0};
        asm_listing(&a, &b);
        if (!write_file(listing, "w", b.s, b.n)) {
            fprintf(stderr, "gp8asm: cannot write %s\n", listing);
            return 1;
        }
        buf_free(&b);
    }
    if (hex) {
        Buf b = {0};
        asm_hex(&a, &b);
        if (!write_file(hex, "w", b.s, b.n)) {
            fprintf(stderr, "gp8asm: cannot write %s\n", hex);
            return 1;
        }
        buf_free(&b);
    }

    int common = 0, reserved = 0;
    for (int k = 0; k < 256; k++) {
        common += k < 0x80 && a.ram_used[k];
        reserved += a.reserved[k];
    }
    const char **pools = malloc((size_t)(a.pool_used.n + 1) * sizeof *pools);
    for (int k = 0; k < a.pool_used.n; k++)
        pools[k] = a.pool_used.e[k].key;
    qsort(pools, (size_t)a.pool_used.n, sizeof *pools, cmp_str);
    Buf window = {0};
    for (int k = 0; k < a.pool_used.n; k++) {
        const bool *used = map_get(&a.pool_used, pools[k])->pval;
        int count = 0;
        for (int b = 0; b < 256; b++)
            count += used[b];
        if (count)
            buf_printf(&window, window.n ? ", %s %d" : "%s %d", pools[k], count);
    }
    printf("%s: %d bytes ROM; RAM: common %d/128 (incl. reserved %d), window %s; "
           "banks %d/62; %d functions linked, %d dropped, %d passes\n",
           out, a.image_count, common + reserved, reserved, window.n ? window.s : "-",
           a.bank_next - 2, a.funcs_in.n, a.funcs_out.n, a.pass_no);
    buf_free(&window);
    free(pools);
    free(out);
    free((char *)a.libdir);
    free(a.incs);
    asm_free(&a);
    return 0;
}
