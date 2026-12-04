/* run_tests.c - GP-8 test runner.
 *
 * The suite has five parts:
 *   - golden output: assemble the sources under tests/golden and compare the
 *     .bin, .lst, .hex, standard output, standard error and exit status with
 *     the files recorded by the current build;
 *   - disassembler round trip: assemble, disassemble, reassemble, and require
 *     the same bytes (from both the raw image and the Intel HEX file);
 *   - simulator: assemble the programs under tests/sim, run them, and compare
 *     the final state, display output and exit status with the recorded output;
 *   - kernel: compare bin/kernel.bin with its golden, boot it and enter the
 *     monitor;
 *   - kernel programs: run the programs under tests/kernel on the kernel, with
 *     typed input, and compare as for the simulator.
 *
 * Run from the repository root; "make test" does. The tools are driven as
 * separate processes, so the suite needs only a C compiler.
 *
 * Text goldens are stored with LF line endings and compared after turning
 * CR LF into LF: the assembler and simulator write text products in text
 * mode, so their bytes depend on the host.
 *
 *     run_tests [--record]
 *
 * --record writes the current output as the new golden files. Use it only
 * when a behavior change is intended; the ground rule is that no output
 * changes.
 */
#include <errno.h>
#include <stdbool.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#include <direct.h>
#define MKDIR(path) _mkdir(path)
#else
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#define MKDIR(path) mkdir(path, 0777)
#endif

#define GOLDEN_DIR "tests/golden"
#define SIM_DIR    "tests/sim"
#define KERNEL_DIR "tests/kernel"
#define TMP_DIR    "tests/tmp"
#define KERNEL_BIN "bin/kernel.bin"
#define PATHLEN    1024
#define CMDBUF     8192

/* cmd.exe splits an unqualified relative command at '/', so name the tools
 * with backslashes there. Arguments may keep forward slashes. */
#ifdef _WIN32
#define ASM_BASE ".\\bin\\gp8asm"
#define DIS_BASE ".\\bin\\gp8dis"
#define SIM_BASE ".\\bin\\gp8"
#else
#define ASM_BASE "bin/gp8asm"
#define DIS_BASE "bin/gp8dis"
#define SIM_BASE "bin/gp8"
#endif

typedef struct {
    const char *name;       /* golden file stem */
    const char *source;     /* source stem under GOLDEN_DIR */
    const char *args;       /* extra gp8asm arguments */
    bool roundtrip;         /* disassemble and reassemble the products */
} AsmCase;

typedef struct {
    const char *name;       /* program and golden file stem */
    const char *args;       /* extra gp8 simulator arguments */
} SimCase;

static const AsmCase asm_cases[] = {
    {"basics",        "basics",        "",                                true},
    {"empty",         "empty",         "",                                true},
    {"macros",        "macros",        "",                                true},
    {"structs",       "structs",       "",                                true},
    {"funcs",         "funcs",         "",                                true},
    {"funcs_nostrip", "funcs",         "--no-strip",                      false},
    {"ram",           "ram",           "",                                true},
    {"segs",          "segs",          "",                                true},
    {"include",       "include",       "",                                true},
    {"incdir",        "incdir",        "-I tests/golden/support/include", true},
    {"prelude",       "prelude",       "",                                true},
    {"flags",         "flags",         "-D FOO=42",                       true},
    {"quirks",        "quirks",        "",                                true},
    {"warnings",      "warnings",      "",                                false},
    {"errors",        "errors",        "",                                false},
    {"skip",          "skip",          "",                                false},
    {"skip_ok",       "skip_ok",       "",                                true},
    {"noprelude",     "noprelude",     "--no-prelude",                    true},
    {"full",          "full",          "--full",                          false},
};

static const SimCase sim_cases[] = {
    {"arith",   ""},
    {"display", "--show-output"},
    {"input",   "--text \"A\""},
    {"trace",   "--trace"},
    {"fault",   ""},
    {"wait",    ""},
};

/* Programs run on the kernel: each source under KERNEL_DIR includes
 * bin/kernel.bin and puts a program in the application area; the arguments
 * type the input that starts and drives it. */
static const SimCase kernel_cases[] = {
    {"readln_kb",   "--type \"mon\\rr\\rab\\r\""},
    {"readln_bank", "--type \"mon\\rr\\rab\\r\""},
    {"load_err",    "--type \"mon\\rl\\r:30000000D1000\\ri\\r\" --show-output"},
};

static int checks, failures;
static bool recording;
static const char *asm_exe, *dis_exe, *sim_exe;
static char exe_buf[3][PATHLEN];

static void die(const char *fmt, ...)
{
    va_list ap;
    fputs("run_tests: ", stderr);
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fputc('\n', stderr);
    exit(2);
}

static void fail(const char *fmt, ...)
{
    va_list ap;
    failures++;
    fputs("FAIL: ", stdout);
    va_start(ap, fmt);
    vprintf(fmt, ap);
    va_end(ap);
    fputc('\n', stdout);
}

static void *xmalloc(size_t n)
{
    void *p = malloc(n ? n : 1);
    if (!p)
        die("out of memory");
    return p;
}

static void *xrealloc(void *p, size_t n)
{
    p = realloc(p, n ? n : 1);
    if (!p)
        die("out of memory");
    return p;
}

static bool file_exists(const char *path)
{
    FILE *f = fopen(path, "rb");
    if (!f)
        return false;
    fclose(f);
    return true;
}

/* The whole file, or NULL if it cannot be read. Always NUL-terminated. */
static char *read_all(const char *path, size_t *len)
{
    FILE *f = fopen(path, "rb");
    if (!f)
        return NULL;
    size_t cap = 4096, n = 0;
    char *buf = xmalloc(cap + 1);
    for (;;) {
        n += fread(buf + n, 1, cap - n, f);
        if (n < cap)
            break;
        cap *= 2;
        buf = xrealloc(buf, cap + 1);
    }
    bool bad = ferror(f) != 0;
    fclose(f);
    if (bad) {
        free(buf);
        return NULL;
    }
    buf[n] = 0;
    *len = n;
    return buf;
}

static bool write_all(const char *path, const char *data, size_t len)
{
    FILE *f = fopen(path, "wb");
    if (!f)
        return false;
    bool ok = fwrite(data, 1, len, f) == len;
    return fclose(f) == 0 && ok;
}

static void copy_file(const char *from, const char *to)
{
    size_t n;
    char *data = read_all(from, &n);
    if (!data)
        die("cannot read %s", from);
    if (!write_all(to, data, n))
        die("cannot write %s", to);
    free(data);
}

/* CR LF -> LF, in place. */
static void normalize_text(char *s, size_t *len)
{
    size_t j = 0;
    for (size_t i = 0; i < *len; i++) {
        if (s[i] == '\r' && i + 1 < *len && s[i + 1] == '\n')
            continue;
        s[j++] = s[i];
    }
    s[j] = 0;
    *len = j;
}

static void snippet(const char *p, char *out, size_t cap)
{
    size_t n = 0;
    while (p[n] && p[n] != '\n' && n + 1 < cap) {
        out[n] = p[n];
        n++;
    }
    out[n] = 0;
}

static void compare_file(const char *label, const char *expected_path,
                         const char *actual_path, bool text)
{
    checks++;
    bool have_expected = file_exists(expected_path);
    bool have_actual = file_exists(actual_path);
    if (!have_expected && !have_actual)
        return;
    if (have_expected != have_actual) {
        fail("%s: %s should %s, but %s", label, expected_path,
             have_expected ? "exist" : "not exist",
             have_actual ? "it does" : "it does not");
        return;
    }
    size_t ne, na;
    char *e = read_all(expected_path, &ne);
    char *a = read_all(actual_path, &na);
    if (!e || !a)
        die("cannot read %s or %s", expected_path, actual_path);
    if (text) {
        normalize_text(e, &ne);
        normalize_text(a, &na);
    }
    if (ne != na || memcmp(e, a, ne != 0 ? ne : 1) != 0) {
        if (text) {
            size_t i = 0, line = 1;
            while (i < ne && i < na && e[i] == a[i]) {
                if (e[i] == '\n')
                    line++;
                i++;
            }
            char es[161], as[161];
            snippet(e + (i < ne ? i : ne), es, sizeof es);
            snippet(a + (i < na ? i : na), as, sizeof as);
            fail("%s: text differs at line %zu (expected %zu bytes, got %zu)\n"
                 "  expected: %s\n  actual:   %s",
                 label, line, ne, na, es, as);
        } else {
            size_t i = 0;
            while (i < ne && i < na && e[i] == a[i])
                i++;
            fail("%s: bytes differ at offset 0x%zX (expected %zu bytes, got %zu)",
                 label, i, ne, na);
        }
    }
    free(e);
    free(a);
}

static void record_file(const char *actual_path, const char *expected_path, bool text)
{
    if (!file_exists(actual_path)) {
        remove(expected_path);
        return;
    }
    if (!text) {
        copy_file(actual_path, expected_path);
        return;
    }
    size_t n;
    char *s = read_all(actual_path, &n);
    if (!s)
        die("cannot read %s", actual_path);
    normalize_text(s, &n);
    if (!write_all(expected_path, s, n))
        die("cannot write %s", expected_path);
    free(s);
}

/* In --record mode this stores the output; otherwise it compares it. */
static void check_file(const char *label, const char *actual_path,
                       const char *expected_path, bool text)
{
    if (recording) {
        checks++;
        record_file(actual_path, expected_path, text);
    } else {
        compare_file(label, expected_path, actual_path, text);
    }
}

/* system() returns the program's status on Windows and a wait status on
 * POSIX. */
static int status_code(int rc)
{
#ifdef _WIN32
    return rc;
#else
    if (rc == -1)
        return -1;
    if (WIFEXITED(rc))
        return WEXITSTATUS(rc);
    return 128 + WTERMSIG(rc);
#endif
}

static int run_cmd(const char *what, const char *cmd, const char *out_path,
                   const char *err_path)
{
    char full[CMDBUF + 2 * PATHLEN + 32];
    snprintf(full, sizeof full, "%s > %s 2> %s", cmd, out_path, err_path);
    int rc = system(full);
    if (rc == -1) {
        fail("%s: could not start the command", what);
        return -1;
    }
    return status_code(rc);
}

static void write_exit(const char *path, int status)
{
    char buf[32];
    int n = snprintf(buf, sizeof buf, "%d\n", status);
    if (!write_all(path, buf, (size_t)n))
        die("cannot write %s", path);
}

/* Assemble source into bin/lst/hex. lst or hex may be NULL when only the
 * binary is wanted. */
static int assemble(const char *what, const char *source, const char *bin,
                    const char *lst, const char *hex, const char *extra,
                    const char *out_path, const char *err_path)
{
    char cmd[CMDBUF];
    if (lst && hex)
        snprintf(cmd, sizeof cmd,
                 "%s %s -o %s -l %s --hex %s %s",
                 asm_exe, source, bin, lst, hex, extra);
    else
        snprintf(cmd, sizeof cmd, "%s %s -o %s %s", asm_exe, source, bin, extra);
    return run_cmd(what, cmd, out_path, err_path);
}

static const char *resolve_exe(const char *base, int slot)
{
    if (file_exists(base))
        return base;
    snprintf(exe_buf[slot], sizeof exe_buf[slot], "%s.exe", base);
    return file_exists(exe_buf[slot]) ? exe_buf[slot] : NULL;
}

static void roundtrip(const char *name, const char *bin)
{
    char dis[PATHLEN], re[PATHLEN], out[PATHLEN], err[PATHLEN];
    char cmd[CMDBUF], label[PATHLEN];
    int st;

    snprintf(dis, sizeof dis, TMP_DIR "/rt_%s.dis.asm", name);
    snprintf(re, sizeof re, TMP_DIR "/rt_%s.re.bin", name);
    snprintf(out, sizeof out, TMP_DIR "/rt_%s.out", name);
    snprintf(err, sizeof err, TMP_DIR "/rt_%s.err", name);

    snprintf(cmd, sizeof cmd, "%s %s -o %s", dis_exe, bin, dis);
    st = run_cmd("disassemble (binary)", cmd, out, err);
    if (st != 0) {
        fail("%s: disassembler failed on the binary (status %d)", name, st);
        return;
    }
    st = assemble("reassemble (binary)", dis, re, NULL, NULL, "--no-prelude",
                  out, err);
    if (st != 0) {
        fail("%s: reassembling the disassembly failed (status %d)", name, st);
        return;
    }
    snprintf(label, sizeof label, "%s: disassembler round trip (binary)", name);
    compare_file(label, bin, re, false);
}

static void roundtrip_hex(const char *name, const char *bin)
{
    char hex[PATHLEN], dis[PATHLEN], re[PATHLEN], out[PATHLEN], err[PATHLEN];
    char cmd[CMDBUF], label[PATHLEN];
    int st;

    snprintf(hex, sizeof hex, TMP_DIR "/%s.hex", name);
    snprintf(dis, sizeof dis, TMP_DIR "/rt_%s.hex.dis.asm", name);
    snprintf(re, sizeof re, TMP_DIR "/rt_%s.hex.re.bin", name);
    snprintf(out, sizeof out, TMP_DIR "/rt_%s.hex.out", name);
    snprintf(err, sizeof err, TMP_DIR "/rt_%s.hex.err", name);
    if (!file_exists(hex)) {
        fail("%s: no HEX file to disassemble", name);
        return;
    }
    snprintf(cmd, sizeof cmd, "%s %s -o %s", dis_exe, hex, dis);
    st = run_cmd("disassemble (HEX)", cmd, out, err);
    if (st != 0) {
        fail("%s: disassembler failed on the HEX file (status %d)", name, st);
        return;
    }
    st = assemble("reassemble (HEX)", dis, re, NULL, NULL, "--no-prelude",
                  out, err);
    if (st != 0) {
        fail("%s: reassembling the HEX disassembly failed (status %d)", name, st);
        return;
    }
    snprintf(label, sizeof label, "%s: disassembler round trip (HEX)", name);
    compare_file(label, bin, re, false);
}

static void run_asm_case(const AsmCase *c)
{
    char src[PATHLEN], bin[PATHLEN], lst[PATHLEN], hex[PATHLEN];
    char out[PATHLEN], err[PATHLEN], exitf[PATHLEN];
    char gbin[PATHLEN], glst[PATHLEN], ghex[PATHLEN];
    char gout[PATHLEN], gerr[PATHLEN], gexit[PATHLEN];
    int before = failures, st;

    snprintf(src, sizeof src, GOLDEN_DIR "/%s.asm", c->source);
    snprintf(bin, sizeof bin, TMP_DIR "/%s.bin", c->name);
    snprintf(lst, sizeof lst, TMP_DIR "/%s.lst", c->name);
    snprintf(hex, sizeof hex, TMP_DIR "/%s.hex", c->name);
    snprintf(out, sizeof out, TMP_DIR "/%s.stdout", c->name);
    snprintf(err, sizeof err, TMP_DIR "/%s.stderr", c->name);
    snprintf(exitf, sizeof exitf, TMP_DIR "/%s.exit", c->name);
    snprintf(gbin, sizeof gbin, GOLDEN_DIR "/%s.bin", c->name);
    snprintf(glst, sizeof glst, GOLDEN_DIR "/%s.lst", c->name);
    snprintf(ghex, sizeof ghex, GOLDEN_DIR "/%s.hex", c->name);
    snprintf(gout, sizeof gout, GOLDEN_DIR "/%s.stdout", c->name);
    snprintf(gerr, sizeof gerr, GOLDEN_DIR "/%s.stderr", c->name);
    snprintf(gexit, sizeof gexit, GOLDEN_DIR "/%s.exit", c->name);

    remove(bin);
    remove(lst);
    remove(hex);
    remove(out);
    remove(err);
    remove(exitf);

    st = assemble(c->name, src, bin, lst, hex, c->args, out, err);
    write_exit(exitf, st);
    if (st < 0)
        return;

    check_file("binary", bin, gbin, false);
    check_file("listing", lst, glst, true);
    check_file("HEX", hex, ghex, true);
    check_file("standard output", out, gout, true);
    check_file("standard error", err, gerr, true);
    check_file("exit status", exitf, gexit, true);

    if (!recording && st == 0 && c->roundtrip) {
        roundtrip(c->name, bin);
        roundtrip_hex(c->name, bin);
    }
    printf("%s %s\n", failures == before ? "PASS" : "FAIL", c->name);
}

static void run_sim_case(const SimCase *c)
{
    char src[PATHLEN], bin[PATHLEN], out[PATHLEN], err[PATHLEN], exitf[PATHLEN];
    char cmd[CMDBUF];
    int before = failures, st;

    snprintf(src, sizeof src, SIM_DIR "/%s.asm", c->name);
    snprintf(bin, sizeof bin, TMP_DIR "/sim_%s.bin", c->name);
    snprintf(out, sizeof out, TMP_DIR "/sim_%s.stdout", c->name);
    snprintf(err, sizeof err, TMP_DIR "/sim_%s.stderr", c->name);
    snprintf(exitf, sizeof exitf, TMP_DIR "/sim_%s.exit", c->name);

    remove(bin);
    remove(out);
    remove(err);
    st = assemble("assemble simulator program", src, bin, NULL, NULL,
                  "--no-prelude", out, err);
    if (st != 0) {
        fail("%s: could not assemble the simulator program (status %d)",
             c->name, st);
        return;
    }
    snprintf(cmd, sizeof cmd, "%s %s %s", sim_exe, bin, c->args);
    st = run_cmd(c->name, cmd, out, err);
    write_exit(exitf, st);
    if (st < 0)
        return;

    snprintf(src, sizeof src, SIM_DIR "/%s.stdout", c->name);
    check_file("simulator output", out, src, true);
    snprintf(src, sizeof src, SIM_DIR "/%s.stderr", c->name);
    check_file("simulator error", err, src, true);
    snprintf(src, sizeof src, SIM_DIR "/%s.exit", c->name);
    check_file("simulator exit status", exitf, src, true);
    printf("%s %s (simulator)\n", failures == before ? "PASS" : "FAIL", c->name);
}

/* A program on the kernel (kernel_cases): assemble it with the kernel's
 * include file and image, run it with the typed input, and compare the
 * display, final state and exit status with the recorded files. */
static void run_kernel_case(const SimCase *c)
{
    char src[PATHLEN], bin[PATHLEN], out[PATHLEN], err[PATHLEN], exitf[PATHLEN];
    char cmd[CMDBUF];
    int before = failures, st;

    snprintf(src, sizeof src, KERNEL_DIR "/%s.asm", c->name);
    snprintf(bin, sizeof bin, TMP_DIR "/kernel_%s.bin", c->name);
    snprintf(out, sizeof out, TMP_DIR "/kernel_%s.stdout", c->name);
    snprintf(err, sizeof err, TMP_DIR "/kernel_%s.stderr", c->name);
    snprintf(exitf, sizeof exitf, TMP_DIR "/kernel_%s.exit", c->name);

    remove(bin);
    remove(out);
    remove(err);
    st = assemble("assemble kernel program", src, bin, NULL, NULL,
                  "-I kernel -I .", out, err);
    if (st != 0) {
        fail("%s: could not assemble the kernel program (status %d)", c->name, st);
        return;
    }
    snprintf(cmd, sizeof cmd, "%s %s %s", sim_exe, bin, c->args);
    st = run_cmd(c->name, cmd, out, err);
    write_exit(exitf, st);
    if (st < 0)
        return;

    snprintf(src, sizeof src, KERNEL_DIR "/%s.stdout", c->name);
    check_file("kernel program output", out, src, true);
    snprintf(src, sizeof src, KERNEL_DIR "/%s.stderr", c->name);
    check_file("kernel program error", err, src, true);
    snprintf(src, sizeof src, KERNEL_DIR "/%s.exit", c->name);
    check_file("kernel program exit status", exitf, src, true);
    printf("%s %s (kernel program)\n", failures == before ? "PASS" : "FAIL", c->name);
}

/* The kernel: the Makefile builds bin/kernel.bin; this test pins the image
 * with a golden file and checks that it boots and enters the monitor. */
static void run_kernel_test(void)
{
    char out[PATHLEN], err[PATHLEN], exitf[PATHLEN], cmd[CMDBUF];
    int before = failures, st;

    snprintf(out, sizeof out, TMP_DIR "/kernel.stdout");
    snprintf(err, sizeof err, TMP_DIR "/kernel.stderr");
    snprintf(exitf, sizeof exitf, TMP_DIR "/kernel.exit");
    remove(out);
    remove(err);
    remove(exitf);

    if (!file_exists(KERNEL_BIN)) {
        fail("kernel: %s is missing (run make kernel)", KERNEL_BIN);
        return;
    }
    check_file("kernel image", KERNEL_BIN, GOLDEN_DIR "/kernel.bin", false);

    snprintf(cmd, sizeof cmd,
             "%s %s --type \"mon\\ri\\r\" --max 5000000",
             sim_exe, KERNEL_BIN);
    st = run_cmd("kernel boot", cmd, out, err);
    write_exit(exitf, st);
    if (st < 0)
        return;
    check_file("kernel boot output", out, GOLDEN_DIR "/kernel.stdout", true);
    check_file("kernel boot error", err, GOLDEN_DIR "/kernel.stderr", true);
    check_file("kernel boot exit status", exitf, GOLDEN_DIR "/kernel.exit", true);
    printf("%s kernel (boot + monitor)\n", failures == before ? "PASS" : "FAIL");
}

int main(int argc, char **argv)
{
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--record")) {
            recording = true;
        } else if (!strcmp(argv[i], "-h") || !strcmp(argv[i], "--help")) {
            puts("usage: run_tests [--record]\n"
                 "\n"
                 "  --record   replace the golden files with the current output\n");
            return 0;
        } else {
            die("unknown option %s (try --help)", argv[i]);
        }
    }

    asm_exe = resolve_exe(ASM_BASE, 0);
    dis_exe = resolve_exe(DIS_BASE, 1);
    sim_exe = resolve_exe(SIM_BASE, 2);
    if (!asm_exe || !dis_exe || !sim_exe)
        die("the tools are not built; run make first");
    if (MKDIR(TMP_DIR) != 0 && errno != EEXIST)
        die("cannot create %s", TMP_DIR);

    for (size_t i = 0; i < sizeof asm_cases / sizeof asm_cases[0]; i++)
        run_asm_case(&asm_cases[i]);
    for (size_t i = 0; i < sizeof sim_cases / sizeof sim_cases[0]; i++)
        run_sim_case(&sim_cases[i]);
    run_kernel_test();
    for (size_t i = 0; i < sizeof kernel_cases / sizeof kernel_cases[0]; i++)
        run_kernel_case(&kernel_cases[i]);

    printf("\n%u assembler case(s), %u simulator case(s), 1 kernel boot, "
           "%u kernel program(s), %d check(s), %d failure(s)\n",
           (unsigned)(sizeof asm_cases / sizeof asm_cases[0]),
           (unsigned)(sizeof sim_cases / sizeof sim_cases[0]),
           (unsigned)(sizeof kernel_cases / sizeof kernel_cases[0]), checks, failures);
    if (recording)
        puts("golden files recorded");
    return failures ? 1 : 0;
}
