/* gp8fs.c - build GP-8 flash images with a file system, and read them.
 *
 *     gp8fs image -o IMAGE [-k KERNEL] [--app APP] [--system]
 *                 [--file FSPATH=HOSTFILE]... [-I DIR]...
 *     gp8fs ls IMAGE [PATH]
 *     gp8fs cat IMAGE PATH
 *     gp8fs tree IMAGE
 *     gp8fs check IMAGE
 *     gp8fs poke IMAGE OFFSET=BYTE...
 *
 * An image is the 512KiB flash as a programmer would write it: the kernel
 * at 0x0000, an optional application at APP_START, and a formatted GPFS
 * holding /bin and the files given. A host file ending in .asm is assembled
 * into a GP8K executable: "G8", its load address (little-endian), then its
 * bytes from there to the last one, gaps filled with 0xFF.
 *
 * By default the kernel image is kernel.bin next to this program, and
 * sources are assembled with the kernel directory (../kernel from this
 * program) on the include path, which holds kernel.inc. --system puts the
 * system's programs in /bin, built from ../progs.
 */
#include "gpfs.h"
#include "../asm/asm.h"

#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#include <windows.h>
#endif

/* The application area, page 0 0x6000-0xFFFF (spec/kernel.md §1). */
#define APP_START 0x6000

static const char *usage =
    "usage: gp8fs image -o IMAGE [-k KERNEL] [--app APP] [--system]\n"
    "                   [--file FSPATH=HOSTFILE]... [-I DIR]...\n"
    "       gp8fs ls IMAGE [PATH]\n"
    "       gp8fs cat IMAGE PATH\n"
    "       gp8fs tree IMAGE\n"
    "       gp8fs check IMAGE\n"
    "       gp8fs poke IMAGE OFFSET=BYTE...\n"
    "\n"
    "image: write a 512KiB flash image with the kernel and a file system\n"
    "  -o FILE                the image to write\n"
    "  -k FILE                the kernel image (default: kernel.bin next to gp8fs)\n"
    "  --app FILE             an application at $6000 (.asm or Intel .hex)\n"
    "  --system               the system's programs and help text in /bin\n"
    "  --file FSPATH=HOSTFILE put a file on the disk; a .asm file is assembled\n"
    "                         into an executable\n"
    "  -I DIR                 an include directory for .asm files\n"
    "\n"
    "poke: set bytes of an image in place, to test how the kernel copes with\n"
    "damaged flash (OFFSET and BYTE in hex)\n";

static const char *prog_dir;    /* this program's directory */
static const char **incs;       /* include directories for .asm files */
static int nincs;

static void die(const char *fmt, ...)
{
    va_list ap;
    fputs("gp8fs: ", stderr);
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fputc('\n', stderr);
    exit(1);
}

static void *xmalloc(size_t n)
{
    void *p = malloc(n ? n : 1);
    if (!p)
        die("out of memory");
    return p;
}

static bool ends_with(const char *s, const char *suffix)
{
    size_t n = strlen(s), k = strlen(suffix);
    return n >= k && !strcmp(s + n - k, suffix);
}

static char *program_dir(const char *argv0)
{
    char exe[4096];
#ifdef _WIN32
    DWORD n = GetModuleFileNameA(NULL, exe, sizeof exe);
    if (n == 0 || n >= sizeof exe)
        snprintf(exe, sizeof exe, "%s", argv0);
#else
    snprintf(exe, sizeof exe, "%s", argv0);
#endif
    char *abs = path_abs(exe), *dir = path_dirname(abs);
    free(abs);
    return dir;
}

/* $GP8_LIB, or ../lib from this program: where prelude.inc is. */
static char *library_dir(void)
{
    const char *env = getenv("GP8_LIB");
    if (env && *env) {
        char *d = xmalloc(strlen(env) + 1);
        return strcpy(d, env);
    }
    char *parent = path_dirname(prog_dir), *lib = path_join(parent, "lib");
    free(parent);
    return lib;
}

static uint8_t *read_flash(const char *path)
{
    size_t len;
    char *data = read_file(path, &len);
    if (!data)
        die("cannot read %s", path);
    if (len > GPFS_FLASH_SIZE)
        die("%s: larger than the 512KiB flash", path);
    uint8_t *flash = xmalloc(GPFS_FLASH_SIZE);
    memset(flash, 0xFF, GPFS_FLASH_SIZE);
    memcpy(flash, data, len);
    free(data);
    return flash;
}

/* ---- applications ------------------------------------------------------- */

/* An application's bytes by address (-1: none), from a source or a HEX
 * file; returns the number of bytes. Exits on any error. */
typedef struct {
    int16_t *image;         /* GPFS_FLASH_SIZE entries */
    int lo, hi, count;
} Program;

static void assemble(const char *path, Program *p)
{
    Asm a;
    asm_init(&a);
    a.incs = incs;
    a.nincs = nincs;
    a.libdir = library_dir();
    int errors = asm_file(&a, path);
    if (errors < 0)
        die("cannot read %s", path);
    if (errors) {
        fputs(a.errors.s, stderr);
        die("%s does not assemble: %d error(s)", path, errors);
    }
    if (a.warnings.n)
        fputs(a.warnings.s, stderr);
    p->image = xmalloc(GPFS_FLASH_SIZE * sizeof *p->image);
    for (long i = 0; i < GPFS_FLASH_SIZE; i++)
        p->image[i] = i <= FLASH_TOP ? a.image[i] : -1;
    free((char *)a.libdir);
    asm_free(&a);
}

static int hex_byte(const char *s, bool *ok)
{
    if (!is_hex(s[0]) || !is_hex(s[1])) {
        *ok = false;
        return 0;
    }
    return hex_value(s[0]) << 4 | hex_value(s[1]);
}

/* Intel HEX: data (type 0), extended linear address (4) and end (1). */
static void read_hex(const char *path, Program *p)
{
    size_t len;
    char *text = read_file(path, &len);
    long upper = 0;
    if (!text)
        die("cannot read %s", path);
    p->image = xmalloc(GPFS_FLASH_SIZE * sizeof *p->image);
    for (long i = 0; i < GPFS_FLASH_SIZE; i++)
        p->image[i] = -1;
    int lineno = 0;
    for (char *line = text; line && *line;) {
        char *next = strchr(line, '\n');
        if (next)
            *next++ = 0;
        lineno++;
        while (*line && is_space((unsigned char)*line))
            line++;
        size_t n = strlen(line);
        while (n && is_space((unsigned char)line[n - 1]))
            line[--n] = 0;
        if (line[0] == ':') {
            uint8_t rec[300];
            size_t nrec = (n - 1) / 2;
            bool ok = (n - 1) % 2 == 0 && nrec >= 4 && nrec <= sizeof rec;
            for (size_t k = 0; ok && k < nrec; k++)
                rec[k] = (uint8_t)hex_byte(line + 1 + 2 * k, &ok);
            if (!ok || nrec < 4u + rec[0])
                die("%s:%d: bad HEX record", path, lineno);
            long addr = rec[1] << 8 | rec[2];
            if (rec[3] == 0) {
                for (int k = 0; k < rec[0]; k++) {
                    long at = upper + addr + k;
                    if (at >= GPFS_FLASH_SIZE)
                        die("%s:%d: address $%lX is outside the flash", path, lineno, at);
                    p->image[at] = rec[4 + k];
                }
            } else if (rec[3] == 4) {
                upper = (long)(rec[4] << 8 | rec[5]) << 16;
            } else if (rec[3] == 1) {
                break;
            }
        }
        line = next;
    }
    free(text);
}

/* Assemble or read an application, and check it lies in APP_START-0xFFFF. */
static void application(const char *path, Program *p)
{
    if (ends_with(path, ".hex") || ends_with(path, ".HEX"))
        read_hex(path, p);
    else
        assemble(path, p);
    p->lo = -1;
    p->count = 0;
    int bad = -1;
    for (long i = 0; i < GPFS_FLASH_SIZE; i++)
        if (p->image[i] >= 0) {
            if (p->lo < 0)
                p->lo = (int)i;
            p->hi = (int)i;
            p->count++;
            if ((i < APP_START || i > 0xFFFF) && bad < 0)
                bad = (int)i;
        }
    if (!p->count)
        die("%s: application contains no code", path);
    if (bad >= 0)
        die("%s: application code at $%04X is outside $%04X-$FFFF; use .org APP_START",
            path, bad, APP_START);
}

/* A GP8K executable: "G8", the load address, the bytes. */
static uint8_t *executable(const char *path, size_t *len)
{
    Program p;
    application(path, &p);
    *len = 4 + (size_t)(p.hi - p.lo + 1);
    uint8_t *exe = xmalloc(*len);
    exe[0] = 'G';
    exe[1] = '8';
    exe[2] = (uint8_t)(p.lo & 0xFF);
    exe[3] = (uint8_t)(p.lo >> 8);
    for (int a = p.lo; a <= p.hi; a++)
        exe[4 + a - p.lo] = p.image[a] >= 0 ? (uint8_t)p.image[a] : 0xFF;
    free(p.image);
    return exe;
}

/* ---- image -------------------------------------------------------------- */

typedef struct {
    char *fspath;
    const char *host;
} FileSpec;

/* A path given again keeps its place and takes the new file. */
static void add_file(FileSpec *files, int *nfiles, char *fspath, const char *host)
{
    int k = 0;
    while (k < *nfiles && strcmp(files[k].fspath, fspath))
        k++;
    if (k == *nfiles)
        files[(*nfiles)++].fspath = fspath;
    else
        free(fspath);
    files[k].host = host;
}

static int cmp_str(const void *x, const void *y)
{
    return strcmp(*(char *const *)x, *(char *const *)y);
}

/* Every file's path under path, into names. */
static void collect(Gpfs *fs, const char *path, int id, char ***names, int *n, int depth)
{
    GpfsEntry kids[GPFS_SLOTS];
    int k = gpfs_children(fs, id, kids);
    if (depth > 64)
        return;
    for (int i = 0; i < k; i++) {
        size_t len = strlen(path) + strlen(kids[i].name) + 2;
        char *full = xmalloc(len);
        snprintf(full, len, "%s/%s", strcmp(path, "/") ? path : "", kids[i].name);
        if (kids[i].type == GPFS_T_DIR) {
            collect(fs, full, kids[i].id, names, n, depth + 1);
            free(full);
        } else {
            char **grown = realloc(*names, (size_t)(*n + 1) * sizeof **names);
            if (!grown)
                die("out of memory");
            *names = grown;
            (*names)[(*n)++] = full;
        }
    }
}

static int cmd_image(int argc, char **argv)
{
    const char *output = NULL, *kernel = NULL, *app = NULL;
    /* The files --system installs, from progs/ (spec/kernel.md section 4). */
    static const char *const system_files[] = {
        "edit.asm", "hexedit.asm", "asm.asm", "cp.asm", "mv.asm", "touch.asm",
        "df.asm", "write.asm", "recv.asm", "help.txt",
    };
    size_t nsystem = sizeof system_files / sizeof system_files[0];
    FileSpec *files = xmalloc(((size_t)argc + nsystem) * sizeof *files);
    int nfiles = 0;
    char *kernel_dir = NULL, *progs_dir = NULL;
    {
        char *parent = path_dirname(prog_dir);
        kernel_dir = path_join(parent, "kernel");
        progs_dir = path_join(parent, "progs");
        free(parent);
    }
    incs = xmalloc((size_t)(argc + 1) * sizeof *incs);
    incs[nincs++] = kernel_dir;

    for (int i = 2; i < argc; i++) {
        const char *s = argv[i];
#define VALUE() (i + 1 < argc ? argv[++i] : (die("%s needs a value", s), ""))
        if (!strcmp(s, "-o") || !strcmp(s, "--output")) {
            output = VALUE();
        } else if (!strcmp(s, "-k") || !strcmp(s, "--kernel")) {
            kernel = VALUE();
        } else if (!strcmp(s, "--app")) {
            app = VALUE();
        } else if (!strcmp(s, "-I")) {
            incs[nincs++] = VALUE();
        } else if (!strncmp(s, "-I", 2)) {
            incs[nincs++] = s + 2;
        } else if (!strcmp(s, "--system")) {
            for (size_t k = 0; k < nsystem; k++) {
                const char *name = system_files[k];
                char *fspath = xmalloc(strlen(name) + 6);
                strcpy(fspath, "/bin/");
                strcat(fspath, name);
                if (ends_with(fspath, ".asm"))
                    fspath[strlen(fspath) - 4] = 0;
                add_file(files, &nfiles, fspath, path_join(progs_dir, name));
            }
        } else if (!strcmp(s, "--file")) {
            const char *spec = VALUE(), *eq = strchr(spec, '=');
            if (!eq || eq == spec || spec[0] != '/')
                die("--file %s: expected /PATH=HOSTFILE", spec);
            char *fspath = xmalloc((size_t)(eq - spec) + 1);
            memcpy(fspath, spec, (size_t)(eq - spec));
            fspath[eq - spec] = 0;
            add_file(files, &nfiles, fspath, eq + 1);
        } else {
            fprintf(stderr, "gp8fs: unexpected argument %s\n%s", s, usage);
            return 2;
        }
#undef VALUE
    }
    if (!output) {
        fprintf(stderr, "gp8fs: image needs -o IMAGE\n%s", usage);
        return 2;
    }

    char *default_kernel = path_join(prog_dir, "kernel.bin");
    uint8_t *flash = read_flash(kernel ? kernel : default_kernel);
    if (app) {
        Program p;
        application(app, &p);
        for (int a = p.lo; a <= p.hi; a++)
            if (p.image[a] >= 0)
                flash[a] = (uint8_t)p.image[a];
        free(p.image);
    }

    Gpfs fs;
    gpfs_format(flash);
    gpfs_mount(&fs, flash);
    if (!gpfs_mkdir(&fs, "/bin"))
        die("%s", fs.err);
    for (int i = 0; i < nfiles; i++) {
        const char *fspath = files[i].fspath, *host = files[i].host;
        uint8_t *data;
        size_t len;
        if (ends_with(host, ".asm")) {
            data = executable(host, &len);
        } else {
            data = (uint8_t *)read_file(host, &len);
            if (!data)
                die("cannot read %s", host);
        }
        const char *slash = strrchr(fspath, '/');
        char *head = xmalloc((size_t)(slash - fspath) + 1);
        memcpy(head, fspath, (size_t)(slash - fspath));
        head[slash - fspath] = 0;
        if (!gpfs_makedirs(&fs, head) || !gpfs_write(&fs, fspath, data, len))
            die("cannot put %s (%lu bytes) on the disk: %s", fspath, (unsigned long)len,
                fs.err);
        free(head);
        free(data);
    }

    FILE *f = fopen(output, "wb");
    if (!f || fwrite(flash, 1, GPFS_FLASH_SIZE, f) != GPFS_FLASH_SIZE || fclose(f))
        die("cannot write %s", output);

    char **names = NULL;
    int n = 0;
    collect(&fs, "/", 0, &names, &n, 0);
    qsort(names, (size_t)n, sizeof *names, cmp_str);
    printf("%s: %d bytes\nGPFS:", output, GPFS_FLASH_SIZE);
    for (int i = 0; i < n; i++) {
        printf("%s %s", i ? "," : "", names[i]);
        free(names[i]);
    }
    int free_secs = gpfs_free_sectors(&fs), total = GPFS_SEC_END - GPFS_SEC_FIRST;
    printf("%s\nGPFS free: %d of %d data sectors (%d KiB)\n", n ? "" : " (no files)",
           free_secs, total, free_secs * GPFS_DATA / 1024);
    free(names);
    free(flash);
    free(default_kernel);
    free(kernel_dir);
    free(incs);
    for (int i = 0; i < nfiles; i++)
        free(files[i].fspath);
    free(files);
    return 0;
}

/* ---- reading ------------------------------------------------------------ */

static int cmp_entry(const void *x, const void *y)
{
    return strcmp(((const GpfsEntry *)x)->name, ((const GpfsEntry *)y)->name);
}

static void tree(Gpfs *fs, int id, const char *indent, int depth)
{
    GpfsEntry kids[GPFS_SLOTS];
    int k = gpfs_children(fs, id, kids);
    char deeper[160];
    if (depth > 64)
        return;
    qsort(kids, (size_t)k, sizeof *kids, cmp_entry);
    snprintf(deeper, sizeof deeper, "%s  ", indent);
    for (int i = 0; i < k; i++) {
        if (kids[i].type == GPFS_T_DIR) {
            printf("%s%s/\n", indent, kids[i].name);
            tree(fs, kids[i].id, deeper, depth + 1);
        } else {
            printf("%s%s  %ld\n", indent, kids[i].name, gpfs_size(fs, &kids[i]));
        }
    }
}

static int cmd_read(int argc, char **argv)
{
    const char *cmd = argv[1];
    bool is_ls = !strcmp(cmd, "ls"), is_cat = !strcmp(cmd, "cat");
    if (argc < 3 || argc > 4 || (is_cat && argc != 4) || (!is_ls && !is_cat && argc != 3)) {
        fputs(usage, stderr);
        return 2;
    }
    Gpfs fs;
    uint8_t *flash = read_flash(argv[2]);
    if (!gpfs_mount(&fs, flash))
        die("%s: %s", argv[2], fs.err);
    const char *path = argc == 4 ? argv[3] : "/";
    GpfsEntry e;
    if (is_cat) {
        size_t len;
        uint8_t *data;
        if (!gpfs_lookup(&fs, path, &e) || !(data = gpfs_read(&fs, &e, &len)))
            die("no such file: %s", path);
#ifdef _WIN32
        _setmode(_fileno(stdout), _O_BINARY);
#endif
        fwrite(data, 1, len, stdout);
        free(data);
    } else if (is_ls) {
        GpfsEntry kids[GPFS_SLOTS];
        if (!gpfs_lookup(&fs, path, &e) || e.type != GPFS_T_DIR)
            die("not a directory: %s", path);
        int k = gpfs_children(&fs, e.id, kids);
        for (int i = 0; i < k; i++) {
            if (kids[i].type == GPFS_T_DIR)
                printf("%s/\n", kids[i].name);
            else
                printf("%s  %ld\n", kids[i].name, gpfs_size(&fs, &kids[i]));
        }
    } else {
        tree(&fs, 0, "", 0);
    }
    free(flash);
    return 0;
}

/* Check an image's file system: exit status 1 if it is damaged. */
static int cmd_check(int argc, char **argv)
{
    if (argc != 3) {
        fputs(usage, stderr);
        return 2;
    }
    Gpfs fs;
    uint8_t *flash = read_flash(argv[2]);
    if (!gpfs_mount(&fs, flash))
        die("%s: %s", argv[2], fs.err);
    int damage = gpfs_check(&fs, stdout);
    free(flash);
    return damage ? 1 : 0;
}

/* Set bytes of an image, for tests of damaged flash. */
static int cmd_poke(int argc, char **argv)
{
    if (argc < 4) {
        fputs(usage, stderr);
        return 2;
    }
    uint8_t *flash = read_flash(argv[2]);
    for (int i = 3; i < argc; i++) {
        char *end;
        unsigned long off = strtoul(argv[i], &end, 16), val;
        if (end == argv[i] || *end != '=' || off >= GPFS_FLASH_SIZE)
            die("poke: expected OFFSET=BYTE in hex, not %s", argv[i]);
        const char *v = end + 1;
        val = strtoul(v, &end, 16);
        if (end == v || *end || val > 0xFF)
            die("poke: expected OFFSET=BYTE in hex, not %s", argv[i]);
        flash[off] = (uint8_t)val;
    }
    FILE *f = fopen(argv[2], "wb");
    if (!f || fwrite(flash, 1, GPFS_FLASH_SIZE, f) != GPFS_FLASH_SIZE || fclose(f))
        die("cannot write %s", argv[2]);
    free(flash);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc < 2) {
        fputs(usage, stderr);
        return 2;
    }
    if (!strcmp(argv[1], "-h") || !strcmp(argv[1], "--help")) {
        fputs(usage, stdout);
        return 0;
    }
    prog_dir = program_dir(argv[0]);
    if (!strcmp(argv[1], "image"))
        return cmd_image(argc, argv);
    if (!strcmp(argv[1], "poke"))
        return cmd_poke(argc, argv);
    if (!strcmp(argv[1], "check"))
        return cmd_check(argc, argv);
    if (!strcmp(argv[1], "ls") || !strcmp(argv[1], "cat") || !strcmp(argv[1], "tree"))
        return cmd_read(argc, argv);
    fprintf(stderr, "gp8fs: unknown command %s\n%s", argv[1], usage);
    return 2;
}
