/* main.c - run a GP-8 program headless, then print the display and CPU state.
 *
 *     gp8 prog.bin                       run a raw image (flash address 0)
 *     gp8 prog.hex --text "12\r"         queue input bytes, then run
 *     gp8 prog.bin --type "q\x11\r"      type one key whenever INP waits
 *     gp8 prog.bin --trace               one line per instruction
 *
 * Exit status: 0 halted, 1 fault, 2 cycle limit, 3 waiting for input.
 */
#include "gp8.h"

#include <ctype.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef _WIN32
#include <windows.h>
#endif

static const char *usage =
    "usage: gp8 PROGRAM [options]\n"
    "\n"
    "PROGRAM is a raw flash image (.bin, up to 512KiB) or Intel HEX (.hex).\n"
    "\n"
    "  --input HEX        queue hex bytes as input, e.g. \"0A 1F\"\n"
    "  --text TEXT        queue text as input bytes (escapes like \\r, \\x11)\n"
    "  --keys KEYS        keypad presses: hex digits, '/' = ENTER, '!' = CLEAR\n"
    "  --type TEXT        type one byte each time INP waits, or after\n"
    "                     --type-delay idle cycles\n"
    "  --type-delay N     cycles before the next typed byte (default 300000)\n"
    "  --max N            cycle limit (default 10000000)\n"
    "  --trace            print every instruction before it runs\n"
    "  --continue-halt    treat HLT as a breakpoint and continue\n"
    "  --show-output      also print the raw output byte stream\n"
    "  --random-ram       power on with random RAM and stack contents\n"
    "  --seed N           seed for --random-ram\n"
    "  --write-off        start with the WRITE switch off\n"
    "  --save-flash FILE  write the 512KiB flash to FILE on exit\n"
    "  --reset-after N    press RESET once N instructions have run\n"
    "  --reset-after-writes N\n"
    "                     press RESET as soon as N flash bytes have been\n"
    "                     programmed (SPM): partway through a write\n"
    "  --flash-log FILE   write each flash program (P ADDR BYTE) and sector\n"
    "                     erase (E ADDR) to FILE, in order\n";

static void die(const char *fmt, const char *arg)
{
    fprintf(stderr, "gp8: ");
    fprintf(stderr, fmt, arg);
    fputc('\n', stderr);
    exit(64);
}

/* ---- program loading --------------------------------------------------- */

static uint8_t *read_file(const char *path, size_t *len)
{
    FILE *f = fopen(path, "rb");
    if (!f)
        die("cannot open %s", path);
    size_t cap = 1 << 16, n = 0;
    uint8_t *buf = malloc(cap);
    for (;;) {
        if (!buf)
            die("out of memory reading %s", path);
        n += fread(buf + n, 1, cap - n, f);
        if (n < cap)
            break;
        cap *= 2;
        buf = realloc(buf, cap);
    }
    if (ferror(f))
        die("cannot read %s", path);
    fclose(f);
    *len = n;
    return buf;
}

static int hexval(int c)
{
    if (c >= '0' && c <= '9') return c - '0';
    c = tolower(c);
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}

/* Intel HEX: data (00), end (01) and extended linear address (04) records. */
static uint8_t *load_hex(const char *path, size_t *len)
{
    size_t n;
    char *text = (char *)read_file(path, &n);
    uint8_t *img = malloc(GP8_FLASH_SIZE);
    if (!img)
        die("out of memory loading %s", path);
    memset(img, 0xFF, GP8_FLASH_SIZE);
    uint32_t upper = 0;
    size_t i = 0;
    while (i < n) {
        size_t end = i;
        while (end < n && text[end] != '\n')
            end++;
        size_t j = i;
        while (j < end && isspace((unsigned char)text[j]))
            j++;
        if (j < end && text[j] == ':') {
            uint8_t rec[300];
            size_t k = 0;
            for (j++; j + 1 < end && k < sizeof rec; j += 2) {
                int hi = hexval(text[j]), lo = hexval(text[j + 1]);
                if (hi < 0 || lo < 0)
                    break;
                rec[k++] = (uint8_t)(hi << 4 | lo);
            }
            if (k < 5 || k < 5u + rec[0])
                die("bad record in %s", path);
            uint32_t addr = (uint32_t)rec[1] << 8 | rec[2];
            if (rec[3] == 1)
                break;
            if (rec[3] == 4)
                upper = ((uint32_t)rec[4] << 8 | rec[5]) << 16;
            if (rec[3] == 0)
                for (uint32_t b = 0; b < rec[0]; b++)
                    img[(upper + addr + b) % GP8_FLASH_SIZE] = rec[4 + b];
        }
        i = end + 1;
    }
    free(text);
    *len = GP8_FLASH_SIZE;
    return img;
}

static uint8_t *load_program(const char *path, size_t *len)
{
    const char *dot = strrchr(path, '.');
    if (dot && (!strcmp(dot, ".hex") || !strcmp(dot, ".HEX")))
        return load_hex(path, len);
    if (dot && (!strcmp(dot, ".asm") || !strcmp(dot, ".s")))
        die("%s: assemble the program first; this simulator loads .bin or .hex", path);
    uint8_t *data = read_file(path, len);
    if (*len > GP8_FLASH_SIZE)
        die("%s: image larger than the 512KiB flash", path);
    return data;
}

/* ---- argument decoding ------------------------------------------------- */

/* Backslash escapes as Python's unicode_escape decodes them (byte values). */
static size_t unescape(const char *s, uint8_t *out)
{
    size_t n = 0;
    while (*s) {
        if (*s != '\\' || !s[1]) {
            out[n++] = (uint8_t)*s++;
            continue;
        }
        s++;
        switch (*s) {
        case '\\': out[n++] = '\\'; s++; break;
        case '\'': out[n++] = '\''; s++; break;
        case '"':  out[n++] = '"';  s++; break;
        case 'a':  out[n++] = 0x07; s++; break;
        case 'b':  out[n++] = 0x08; s++; break;
        case 'f':  out[n++] = 0x0C; s++; break;
        case 'n':  out[n++] = 0x0A; s++; break;
        case 'r':  out[n++] = 0x0D; s++; break;
        case 't':  out[n++] = 0x09; s++; break;
        case 'v':  out[n++] = 0x0B; s++; break;
        case 'x':
            if (hexval(s[1]) >= 0 && hexval(s[2]) >= 0) {
                out[n++] = (uint8_t)(hexval(s[1]) << 4 | hexval(s[2]));
                s += 3;
            } else {
                die("bad \\x escape in %s", s - 1);
            }
            break;
        default:
            if (*s >= '0' && *s <= '7') {
                int v = 0;
                for (int k = 0; k < 3 && *s >= '0' && *s <= '7'; k++)
                    v = v * 8 + (*s++ - '0');
                out[n++] = (uint8_t)v;
            } else {
                out[n++] = '\\';            /* unknown escape: kept as is */
            }
            break;
        }
    }
    return n;
}

static void feed_hex(gp8 *m, const char *s)
{
    char *copy = malloc(strlen(s) + 1);
    if (!copy)
        die("out of memory%s", "");
    strcpy(copy, s);
    for (char *tok = strtok(copy, " ,"); tok; tok = strtok(NULL, " ,")) {
        char *end;
        errno = 0;
        long v = strtol(tok, &end, 16);
        if (*end || errno || v < 0 || v > 255)
            die("input byte out of range: %s", tok);
        if (!gp8_input(m, (uint8_t)v))
            break;
    }
    free(copy);
}

static uint64_t parse_count(const char *s)
{
    char *end;
    errno = 0;
    unsigned long long v = strtoull(s, &end, 10);
    if (*end || errno || s[0] == '-')
        die("not a count: %s", s);
    return v;
}

static uint8_t random_byte(void *ctx)
{
    (void)ctx;
    return (uint8_t)(rand() >> 4);
}

/* ---- output ------------------------------------------------------------ */

static void put_latin1(const uint8_t *p, size_t n)
{
    for (size_t i = 0; i < n; i++) {
        if (p[i] < 0x80) {
            putchar(p[i]);
        } else {
            putchar(0xC0 | p[i] >> 6);
            putchar(0x80 | (p[i] & 0x3F));
        }
    }
}

static void print_display(const gp8 *m)
{
    char row[GP8_LCD_COLS * 4 + 1];
    putchar('+');
    for (int c = 0; c < GP8_LCD_COLS; c++)
        putchar('-');
    puts("+");
    for (int r = 0; r < GP8_LCD_ROWS; r++) {
        gp8_display_row(&m->display, r, row);
        printf("|%s|\n", row);
    }
    putchar('+');
    for (int c = 0; c < GP8_LCD_COLS; c++)
        putchar('-');
    puts("+");
}

/* ---- running ----------------------------------------------------------- */

/* Run up to max cycles. Stops early on HLT, a fault, or an INP waiting on an
 * empty queue (only new input can end that wait). Returns the cycles run.
 * The batching matches the reference VM's runner, so --type delivers keys
 * at the same cycles. */
/* RESET, pressed once (--reset-after, --reset-after-writes). */
static uint64_t reset_instructions = UINT64_MAX, reset_programs = UINT64_MAX;
static bool reset_armed;

static uint64_t run(gp8 *m, uint64_t max)
{
    uint64_t n = 0;
    while (n < max && !gp8_stopped(m)) {
        n++;
        bool done = gp8_cycle(m);
        if (reset_armed && (m->instructions >= reset_instructions ||
                            m->programs >= reset_programs)) {
            reset_armed = false;
            gp8_reset(m);
            continue;
        }
        if (!done && gp8_waiting_for_input(m))
            break;
    }
    return n;
}

/* ---- main -------------------------------------------------------------- */

int main(int argc, char **argv)
{
    const char *program = NULL, *input = NULL, *text = NULL, *keys = NULL;
    const char *type = NULL, *save_flash = NULL, *flash_log = NULL;
    uint64_t type_delay = 300000, max = 10000000;
    unsigned seed = (unsigned)time(NULL);
    bool trace = false, continue_halt = false, show_output = false;
    bool random_ram = false, write_off = false;

    for (int i = 1; i < argc; i++) {
        const char *a = argv[i];
        const char *v = i + 1 < argc ? argv[i + 1] : NULL;
#define VALUE() (v ? (i++, v) : (die("%s needs a value", a), v))
        if (!strcmp(a, "-h") || !strcmp(a, "--help")) {
            fputs(usage, stdout);
            return 0;
        } else if (!strcmp(a, "--input")) input = VALUE();
        else if (!strcmp(a, "--text")) text = VALUE();
        else if (!strcmp(a, "--keys")) keys = VALUE();
        else if (!strcmp(a, "--type")) type = VALUE();
        else if (!strcmp(a, "--type-delay")) type_delay = parse_count(VALUE());
        else if (!strcmp(a, "--max")) max = parse_count(VALUE());
        else if (!strcmp(a, "--seed")) seed = (unsigned)parse_count(VALUE());
        else if (!strcmp(a, "--save-flash")) save_flash = VALUE();
        else if (!strcmp(a, "--flash-log")) flash_log = VALUE();
        else if (!strcmp(a, "--reset-after")) {
            reset_instructions = parse_count(VALUE());
            reset_armed = true;
        } else if (!strcmp(a, "--reset-after-writes")) {
            reset_programs = parse_count(VALUE());
            reset_armed = true;
        }
        else if (!strcmp(a, "--trace")) trace = true;
        else if (!strcmp(a, "--continue-halt")) continue_halt = true;
        else if (!strcmp(a, "--show-output")) show_output = true;
        else if (!strcmp(a, "--random-ram")) random_ram = true;
        else if (!strcmp(a, "--write-off")) write_off = true;
        else if (a[0] == '-' && a[1]) die("unknown option %s (try --help)", a);
        else if (!program) program = a;
        else die("unexpected argument %s", a);
#undef VALUE
    }
    if (!program) {
        fputs(usage, stderr);
        return 64;
    }
#ifdef _WIN32
    SetConsoleOutputCP(CP_UTF8);
#endif

    gp8 *m = gp8_new();
    if (!m)
        die("out of memory%s", "");
    size_t len;
    uint8_t *image = load_program(program, &len);
    gp8_load(m, image, len);
    free(image);
    m->write_enable = !write_off;
    if (flash_log && !(m->flash_log = fopen(flash_log, "w")))
        die("cannot write %s", flash_log);
    if (random_ram) {
        srand(seed);
        gp8_power_on(m, random_byte, NULL);
    }

    if (input)
        feed_hex(m, input);
    uint8_t *buf = NULL;
    if (text) {
        buf = malloc(strlen(text) + 1);
        size_t n = unescape(text, buf);
        for (size_t i = 0; i < n && gp8_input(m, buf[i]); i++)
            ;
        free(buf);
    }
    if (keys) {
        for (const char *k = keys; *k; k++) {
            if (hexval(*k) >= 0)
                gp8_key(m, hexval(*k));
            else if (*k == '/')
                gp8_enter(m);
            else if (*k == '!')
                gp8_clear_input(m);
        }
    }
    uint8_t *typed = NULL;
    size_t ntyped = 0, next_typed = 0;
    if (type) {
        typed = malloc(strlen(type) + 1);
        ntyped = unescape(type, typed);
    }

    uint64_t executed = 0, idle = 0;
    while (executed < max) {
        if (next_typed < ntyped && m->in.count == 0
                && (gp8_waiting_for_input(m) || idle >= type_delay)) {
            gp8_input(m, typed[next_typed++]);
            idle = 0;
        }
        uint64_t n;
        if (next_typed < ntyped) {
            uint64_t chunk = max - executed < 2000 ? max - executed : 2000;
            n = run(m, chunk);
            executed += n;
            idle += n;
            if (gp8_stopped(m)) {
                if (m->state == GP8_HALTED && continue_halt) {
                    gp8_resume(m);
                    continue;
                }
                break;
            }
            continue;
        }
        if (trace) {
            char dis[32];
            gp8_disassemble(m, m->pc, dis, sizeof dis);
            printf("%04X  %-12s A=%02X B=%02X SEL=%c D=%02X\n",
                   m->pc, dis, m->acc[0], m->acc[1], "AB"[m->sel], m->sp);
            n = run(m, 1);
        } else {
            n = run(m, max - executed < 100000 ? max - executed : 100000);
        }
        executed += n;
        if (gp8_waiting_for_input(m))
            break;                          /* nothing else will ever arrive */
        if (gp8_stopped(m)) {
            if (m->state == GP8_HALTED && continue_halt) {
                gp8_resume(m);
                continue;
            }
            break;
        }
        if (n == 0)
            break;
    }
    free(typed);

    gp8_drain_output(m);                    /* let the display finish */
    print_display(m);
    if (show_output) {
        fputs("output bytes: ", stdout);
        put_latin1(m->display.log, m->display.log_len);
        putchar('\n');
    }
    printf("state=%s%s PC=%04X A=%02X B=%02X SEL=%c DEPTH=%u instructions=%llu%s\n",
           gp8_state_names[m->state], m->wait ? "/WAIT" : "", m->pc,
           m->acc[0], m->acc[1], "AB"[m->sel], (unsigned)m->sp,
           (unsigned long long)m->instructions,
           m->mode ? " MODE=U" : "");

    int status;
    if (m->state == GP8_FAULTED) {
        printf("FAULT F%02X: %s (PC points at the faulting instruction)\n",
               m->fault, gp8_fault_text[m->fault]);
        status = 1;
    } else if (m->state == GP8_HALTED) {
        status = 0;
    } else if (gp8_waiting_for_input(m)) {
        puts("waiting for input (INP) and no more input queued");
        status = 3;
    } else {
        printf("stopped after --max %llu cycles\n", (unsigned long long)max);
        status = 2;
    }

    if (save_flash) {
        FILE *f = fopen(save_flash, "wb");
        if (!f || fwrite(m->flash, 1, GP8_FLASH_SIZE, f) != GP8_FLASH_SIZE || fclose(f))
            die("cannot write %s", save_flash);
    }
    if (m->flash_log && fclose(m->flash_log))
        die("cannot write %s", flash_log);
    gp8_free(m);
    return status;
}
