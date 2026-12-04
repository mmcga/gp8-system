/* output.c - the flash image, emission and the binary, Intel HEX and
 * listing products (spec/asm.md section 5).
 */
#include "asm_internal.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
/* ---- output ------------------------------------------------------------ */

void add_listing(Asm *a, int64_t addr, const uint8_t *data, int len, Line *line)
{
    if (a->nlisting == a->caplisting) {
        a->caplisting = a->caplisting ? a->caplisting * 2 : 1024;
        a->listing = realloc(a->listing, (size_t)a->caplisting * sizeof *a->listing);
    }
    uint8_t *copy = NULL;
    if (len) {
        copy = arena_alloc(asm_arena(a), (size_t)len);
        memcpy(copy, data, (size_t)len);
    }
    a->listing[a->nlisting++] = (ListEntry){addr, copy, len, line};
}

int emit(Asm *a, const uint8_t *data, int len, Line *line)
{
    int64_t start = a->pc, clash = -1;
    for (int i = 0; i < len; i++) {
        if (a->pc > FLASH_TOP)
            return asm_fail(a, line, "code runs past the end of the flash ($7FFFF)");
        if (a->pc >= 0) {
            if (a->image[a->pc] >= 0) {
                if (clash < 0)
                    clash = a->pc;
            } else {
                a->image[a->pc] = data[i];
                a->image_count++;
            }
        }
        a->pc++;                            /* keep counting so sizes stay true */
    }
    add_listing(a, start, data, len, line);
    if (clash >= 0)
        return asm_fail(a, line, "overlapping code at $%04llX", (long long)clash);
    return ST_OK;
}

int byte_value(Asm *a, int64_t v, Line *line, const char *what, uint8_t *out)
{
    if (v < -128 || v > 255)
        return asm_fail(a, line, "%s %lld does not fit in a byte", what, (long long)v);
    *out = (uint8_t)v;
    return ST_OK;
}
/* ---- products ---------------------------------------------------------- */

static int64_t top_address(const Asm *a)
{
    for (int64_t k = FLASH_TOP; k >= 0; k--)
        if (a->image[k] >= 0)
            return k;
    return -1;
}

void asm_binary(Asm *a, bool full, uint8_t **data, size_t *len)
{
    int64_t top = top_address(a);
    if (top < 0) {
        *data = NULL;
        *len = 0;
        return;
    }
    size_t end = full ? (top > 0xFFFF ? 0x80000u : 0x10000u) : (size_t)top + 1;
    *data = malloc(end);
    for (size_t k = 0; k < end; k++)
        (*data)[k] = a->image[k] < 0 ? 0xFF : (uint8_t)a->image[k];
    *len = end;
}

static void hex_record(Buf *out, const uint8_t *rec, int n)
{
    int sum = 0;
    buf_putc(out, ':');
    for (int k = 0; k < n; k++) {
        buf_printf(out, "%02X", rec[k]);
        sum += rec[k];
    }
    buf_printf(out, "%02X\n", (-sum) & 0xFF);
}

void asm_hex(Asm *a, Buf *out)
{
    int64_t upper = 0;
    for (int64_t addr = 0; addr <= FLASH_TOP;) {
        if (a->image[addr] < 0) {
            addr++;
            continue;
        }
        if (addr >> 16 != upper) {          /* extended linear address */
            upper = addr >> 16;
            uint8_t rec[6] = {2, 0, 0, 4, (uint8_t)(upper >> 8), (uint8_t)upper};
            hex_record(out, rec, 6);
        }
        uint8_t rec[4 + 16];
        int n = 0;
        int64_t start = addr;
        while (addr <= FLASH_TOP && a->image[addr] >= 0 && n < 16 && addr >> 16 == upper)
            rec[4 + n++] = (uint8_t)a->image[addr++];
        rec[0] = (uint8_t)n;
        rec[1] = (uint8_t)(start >> 8);
        rec[2] = (uint8_t)start;
        rec[3] = 0;
        hex_record(out, rec, 4 + n);
    }
    buf_puts(out, ":00000001FF\n");
}

static int cmp_lower(const void *x, const void *y)
{
    const MapEntry *const *p = x, *const *q = y;
    const char *s = (*p)->key, *t = (*q)->key;
    for (;; s++, t++) {
        int c = (*s >= 'A' && *s <= 'Z') ? *s + 32 : (unsigned char)*s;
        int d = (*t >= 'A' && *t <= 'Z') ? *t + 32 : (unsigned char)*t;
        if (c != d || !c)
            return c != d ? c - d : (*p < *q ? -1 : *p > *q);
    }
}

static bool ends_with(const char *s, const char *suffix)
{
    size_t n = strlen(s), m = strlen(suffix);
    return n >= m && !strcmp(s + n - m, suffix);
}

void asm_listing(Asm *a, Buf *out)
{
    for (int k = 0; k < a->nlisting; k++) {
        ListEntry *e = &a->listing[k];
        if (ends_with(e->line->file, "prelude.inc") && !e->line->parent)
            continue;
        Buf src = {0};
        for (int d = line_depth(e->line); d > 0; d--)
            buf_puts(&src, "  ");
        buf_puts(&src, strip(a, e->line->text));
        if (e->len) {
            char first[16] = "";
            for (int b = 0; b < e->len && b < 4; b++)
                snprintf(first + strlen(first), sizeof first - strlen(first),
                         b ? " %02X" : "%02X", e->data[b]);
            buf_printf(out, "%04llX  %-12s  %s\n", (long long)e->addr, first, src.s);
        } else {
            buf_printf(out, "      %-12s  %s\n", "", src.s);
        }
        for (int b = 4; b < e->len; b += 4) {
            char row[16] = "";
            for (int c = b; c < e->len && c < b + 4; c++)
                snprintf(row + strlen(row), sizeof row - strlen(row),
                         c > b ? " %02X" : "%02X", e->data[c]);
            buf_printf(out, "%04llX  %-12s\n", (long long)(e->addr + b), row);
        }
        buf_free(&src);
    }
    buf_puts(out, "\nFunctions linked:  ");
    for (int k = 0; k < a->funcs_in.n; k++)
        buf_printf(out, k ? " %s@%04llX" : "%s@%04llX", a->funcs_in.f[k].name,
                   (long long)a->funcs_in.f[k].addr);
    buf_puts(out, "\nFunctions dropped: ");
    for (int k = 0; k < a->funcs_out.n; k++)
        buf_printf(out, k ? " %s" : "%s", a->funcs_out.f[k].name);
    int used = 0;
    for (int k = 0; k < 256; k++)
        used += a->ram_used[k];
    buf_printf(out, "\nRAM used: %d bytes\nBanks: ", used);
    for (int k = 0; k < a->bank_map.n; k++) {
        MapEntry *e = &a->bank_map.e[k];
        buf_printf(out, k ? ", %s %lld-%lld" : "%s %lld-%lld", e->key, (long long)e->ival,
                   (long long)(e->ival + (intptr_t)e->pval - 1));
    }
    buf_puts(out, "\n\nSymbols:\n");
    Map *syms = symbols(a);
    MapEntry **sorted = malloc((size_t)(syms->n + 1) * sizeof *sorted);
    for (int k = 0; k < syms->n; k++)
        sorted[k] = &syms->e[k];
    qsort(sorted, (size_t)syms->n, sizeof *sorted, cmp_lower);
    for (int k = 0; k < syms->n; k++)
        if (strncmp(sorted[k]->key, "__", 2))
            buf_printf(out, "  %-24s $%04llX\n", sorted[k]->key,
                       (unsigned long long)sorted[k]->ival & 0xFFFF);
    free(sorted);
}
