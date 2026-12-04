/* gp8dis.c - GP-8 disassembler.
 *
 *     gp8dis prog.bin [--org ADDR] [-o prog.asm]
 *     gp8dis prog.hex [-o prog.asm]
 *
 * Writes assembler source that gp8asm turns back into the same bytes: one
 * instruction per line with its address and bytes in a comment. Invalid
 * opcodes, and a two-byte instruction cut off by the end of the data,
 * become .db; runs of erased bytes (0xFF) become .fill; gaps in a HEX file
 * become .org. ".skipcheck off" lets SKZ/SKN precede any byte, as they may
 * in a binary.
 */
#include "opcodes.h"

#include <ctype.h>
#include <errno.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FLASH_SIZE 0x80000u
#define MIN_FILL 16                 /* shorter runs of 0xFF stay as .db */

static const char *const mnemonic[GP8_NUM_OPCODES] = {
#define OP(code, name, len) [code] = #name,
    GP8_OPCODES(OP)
#undef OP
};

static const uint8_t length[GP8_NUM_OPCODES] = {
#define OP(code, name, len) [code] = len,
    GP8_OPCODES(OP)
#undef OP
};

static const char *usage =
    "usage: gp8dis IMAGE [--org ADDR] [-o OUT]\n"
    "\n"
    "IMAGE is a raw image (.bin, loaded at --org, default 0) or Intel HEX\n"
    "(.hex). The output reassembles to the same bytes with gp8asm.\n";

static void die(const char *fmt, const char *arg)
{
    fprintf(stderr, "gp8dis: ");
    fprintf(stderr, fmt, arg);
    fputc('\n', stderr);
    exit(2);
}

/* The image: which flash addresses hold a byte, and the bytes. */
static uint8_t mem[FLASH_SIZE];
static bool present[FLASH_SIZE];

static char *read_all(const char *path, size_t *len)
{
    FILE *f = fopen(path, "rb");
    if (!f)
        die("cannot open %s", path);
    size_t cap = 1 << 16, n = 0;
    char *buf = malloc(cap + 1);
    for (;;) {
        if (!buf)
            die("out of memory reading %s", path);
        n += fread(buf + n, 1, cap - n, f);
        if (n < cap)
            break;
        cap *= 2;
        buf = realloc(buf, cap + 1);
    }
    fclose(f);
    buf[n] = 0;
    *len = n;
    return buf;
}

static int hexval(int c)
{
    if (c >= '0' && c <= '9') return c - '0';
    c = tolower(c);
    return c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1;
}

static void load_hex(const char *path)
{
    size_t n;
    char *text = read_all(path, &n);
    uint32_t upper = 0;
    for (char *line = strtok(text, "\r\n"); line; line = strtok(NULL, "\r\n")) {
        while (isspace((unsigned char)*line))
            line++;
        if (*line != ':')
            continue;
        uint8_t rec[300];
        size_t k = 0;
        for (char *p = line + 1; p[0] && p[1] && k < sizeof rec; p += 2) {
            int hi = hexval(p[0]), lo = hexval(p[1]);
            if (hi < 0 || lo < 0)
                break;
            rec[k++] = (uint8_t)(hi << 4 | lo);
        }
        if (k < 5 || k < 5u + rec[0])
            die("bad record in %s", path);
        if (rec[3] == 1)
            break;
        if (rec[3] == 4)
            upper = ((uint32_t)rec[4] << 8 | rec[5]) << 16;
        if (rec[3] == 0) {
            for (uint32_t b = 0; b < rec[0]; b++) {
                uint32_t addr = upper + ((uint32_t)rec[1] << 8 | rec[2]) + b;
                if (addr >= FLASH_SIZE)
                    die("address beyond the 512KiB flash in %s", path);
                mem[addr] = rec[4 + b];
                present[addr] = true;
            }
        }
    }
    free(text);
}

static void load_bin(const char *path, uint32_t org)
{
    size_t n;
    char *data = read_all(path, &n);
    if (org + n > FLASH_SIZE)
        die("%s does not fit in the 512KiB flash at that address", path);
    memcpy(mem + org, data, n);
    memset(present + org, true, n);
    free(data);
}

/* ---- output ------------------------------------------------------------ */

static void line(FILE *out, uint32_t addr, const char *text, const uint8_t *bytes, int n)
{
    char comment[40];
    int k = snprintf(comment, sizeof comment, "%04X:", (unsigned)addr);
    for (int i = 0; i < n; i++)
        k += snprintf(comment + k, sizeof comment - (size_t)k, " %02X", bytes[i]);
    fprintf(out, "        %-24s; %s\n", text, comment);
}

static void disassemble(FILE *out, const char *name)
{
    fprintf(out, "; disassembled from %s by gp8dis\n        .skipcheck off\n", name);
    bool at = false;                        /* is the location counter here? */
    for (uint32_t addr = 0; addr < FLASH_SIZE;) {
        if (!present[addr]) {
            addr++;
            at = false;
            continue;
        }
        if (!at) {
            fprintf(out, "        .org $%04X\n", (unsigned)addr);
            at = true;
        }
        uint32_t run = 0;
        while (addr + run < FLASH_SIZE && present[addr + run] && mem[addr + run] == 0xFF)
            run++;
        if (run >= MIN_FILL) {
            char text[32];
            snprintf(text, sizeof text, ".fill %u, $FF", (unsigned)run);
            fprintf(out, "        %-24s; %04X-%04X\n", text, (unsigned)addr,
                    (unsigned)(addr + run - 1));
            addr += run;
            continue;
        }
        uint8_t op = mem[addr];
        char text[32];
        if (op < GP8_NUM_OPCODES && length[op] == 2 && addr + 1 < FLASH_SIZE && present[addr + 1]) {
            snprintf(text, sizeof text, "%s $%02X", mnemonic[op], mem[addr + 1]);
            line(out, addr, text, mem + addr, 2);
            addr += 2;
        } else if (op < GP8_NUM_OPCODES && length[op] == 1) {
            line(out, addr, mnemonic[op], mem + addr, 1);
            addr++;
        } else {
            snprintf(text, sizeof text, ".db $%02X", op);
            line(out, addr, text, mem + addr, 1);
            addr++;
        }
    }
}

int main(int argc, char **argv)
{
    const char *input = NULL, *output = NULL;
    uint32_t org = 0;
    for (int i = 1; i < argc; i++) {
        const char *a = argv[i];
        if (!strcmp(a, "-h") || !strcmp(a, "--help")) {
            fputs(usage, stdout);
            return 0;
        } else if ((!strcmp(a, "-o") || !strcmp(a, "--output")) && i + 1 < argc) {
            output = argv[++i];
        } else if (!strcmp(a, "--org") && i + 1 < argc) {
            const char *v = argv[++i];
            char *end;
            errno = 0;
            unsigned long n = strtoul(v[0] == '$' ? v + 1 : v, &end, v[0] == '$' ? 16 : 0);
            if (*end || errno || n >= FLASH_SIZE)
                die("bad --org address %s", v);
            org = (uint32_t)n;
        } else if (a[0] == '-' && a[1]) {
            die("unknown option %s (try --help)", a);
        } else if (!input) {
            input = a;
        } else {
            die("unexpected argument %s", a);
        }
    }
    if (!input) {
        fputs(usage, stderr);
        return 2;
    }
    const char *dot = strrchr(input, '.');
    if (dot && (!strcmp(dot, ".hex") || !strcmp(dot, ".HEX")))
        load_hex(input);
    else
        load_bin(input, org);
    FILE *out = output ? fopen(output, "w") : stdout;
    if (!out)
        die("cannot write %s", output);
    disassemble(out, input);
    if (output && fclose(out))
        die("cannot write %s", output);
    return 0;
}
