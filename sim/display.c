/* display.c - the display: text grid and glyphs (spec/isa.md section 9.2),
 * framebuffer (9.3) and the controller's timing (10).
 *
 * This model keeps what each cell shows and the glyph table's state; it
 * does not draw dots.
 */
#include "devices.h"

#include <stdlib.h>
#include <string.h>

/* Built-in symbols, at their code page 437 positions. */
static const struct {
    uint8_t code;
    const char *utf8;
} symbols[] = {
    {0x01, "☺"}, {0x02, "☻"}, {0x03, "♥"}, {0x04, "♦"},
    {0x05, "♣"}, {0x06, "♠"}, {0x0B, "♂"}, {0x0E, "♫"},
    {0x0F, "☼"}, {0x10, "►"}, {0x11, "◄"}, {0x12, "↕"},
    {0x13, "‼"}, {0x14, "¶"}, {0x15, "§"}, {0x16, "▬"},
    {0x17, "↨"}, {0x18, "↑"}, {0x19, "↓"}, {0x1C, "∟"},
    {0x1D, "↔"}, {0x1E, "▲"}, {0x1F, "▼"}, {0x7F, "⌂"},
    {0xFF, "█"},
};
#define NSYMBOLS (sizeof symbols / sizeof symbols[0])

#define TEXT_BOX    "□"   /* a cell showing the box */
#define TEXT_ARROW  "→"   /* 0x1A */
#define TEXT_CUSTOM "¤"   /* a glyph defined with ESC D */

static bool is_symbol(uint8_t code)
{
    for (size_t i = 0; i < NSYMBOLS; i++)
        if (symbols[i].code == code)
            return true;
    return false;
}

/* ---- the text grid (section 9.2) --------------------------------------- */

static void blank_grid(gp8_display *d)
{
    for (int r = 0; r < GP8_LCD_ROWS; r++)
        for (int c = 0; c < GP8_LCD_COLS; c++)
            d->cells[r][c] = ' ';
}

/* FF, CLO: clear the grid and home the cursor; glyphs are kept. */
static void clear_text(gp8_display *d)
{
    blank_grid(d);
    d->row = d->col = 0;
    d->pending = GP8_PEND_NONE;
    d->in_escape = false;
    d->esc_len = 0;
}

/* Advance a row; below the last row the grid is cleared (no scrolling). */
static void advance_row(gp8_display *d)
{
    d->row++;
    d->col = 0;
    if (d->row >= GP8_LCD_ROWS) {
        blank_grid(d);
        d->row = 0;
    }
}

static void resolve(gp8_display *d)
{
    if (d->pending != GP8_PEND_NONE) {
        advance_row(d);
        d->pending = GP8_PEND_NONE;
    }
}

static uint16_t cell_for(const gp8_display *d, uint8_t b)
{
    if (b == 0x1A || (b >= 0x20 && b <= 0x7E) || d->defined[b])
        return b;
    return GP8_CELL_BOX;
}

static void write_byte(gp8_display *d, uint8_t b);

static void escape(gp8_display *d, uint8_t b)
{
    d->esc[d->esc_len++] = b;
    switch (d->esc[0]) {
    case 'C':
        if (d->esc_len < 2)
            return;
        d->cursor_mode = d->esc[1] & 7;
        break;
    case 'D':
        if (d->esc_len < 10)
            return;
        if (is_symbol(d->esc[1]) || d->esc[1] >= 0x80) {
            uint8_t code = d->esc[1];
            for (int i = 0; i < 8; i++)
                d->glyph[code][i] = d->esc[2 + i] & 0x0F;
            d->defined[code] = true;
            d->builtin[code] = false;
        }
        break;
    case 'Y':
        if (d->esc_len < 3)
            return;
        d->row = d->esc[1] < GP8_LCD_ROWS - 1 ? d->esc[1] : GP8_LCD_ROWS - 1;
        d->col = d->esc[2] < GP8_LCD_COLS - 1 ? d->esc[2] : GP8_LCD_COLS - 1;
        d->pending = GP8_PEND_NONE;
        break;
    case 'K':
        if (d->pending != GP8_PEND_WRAP)
            for (int c = d->col; c < GP8_LCD_COLS; c++)
                d->cells[d->row][c] = ' ';
        break;
    default:                                /* drop the ESC, process b */
        d->in_escape = false;
        d->esc_len = 0;
        write_byte(d, b);
        return;
    }
    d->in_escape = false;
    d->esc_len = 0;
}

static void write_byte(gp8_display *d, uint8_t b)
{
    if (d->in_escape) {
        escape(d, b);
        return;
    }
    switch (b) {
    case 0x1B:                              /* ESC */
        d->in_escape = true;
        d->esc_len = 0;
        break;
    case 0x00:                              /* NUL */
        break;
    case 0x07:                              /* BEL */
        d->bells++;
        break;
    case 0x08:                              /* BS */
        if (d->pending != GP8_PEND_NONE) {
            d->pending = GP8_PEND_NONE;
        } else if (d->col) {
            d->col--;
        } else if (d->row) {
            d->row--;
            d->col = GP8_LCD_COLS - 1;
        }
        break;
    case 0x09: {                            /* TAB */
        resolve(d);
        int col = (d->col / 4 + 1) * 4;
        if (col >= GP8_LCD_COLS) {
            d->col = GP8_LCD_COLS - 1;
            d->pending = GP8_PEND_WRAP;
        } else {
            d->col = col;
        }
        break;
    }
    case 0x0A:                              /* LF */
        if (d->pending == GP8_PEND_NEWLINE)
            advance_row(d);
        d->pending = GP8_PEND_NEWLINE;
        break;
    case 0x0C:                              /* FF */
        clear_text(d);
        break;
    case 0x0D:                              /* CR */
        if (d->pending == GP8_PEND_WRAP) {
            d->pending = GP8_PEND_NONE;
            d->col = 0;
        } else if (d->pending == GP8_PEND_NONE) {
            d->col = 0;
        }
        break;
    default:
        resolve(d);
        d->cells[d->row][d->col] = cell_for(d, b);
        if (d->col == GP8_LCD_COLS - 1)
            d->pending = GP8_PEND_WRAP;     /* deferred wrap */
        else
            d->col++;
        break;
    }
}

static const char *cell_text(const gp8_display *d, uint16_t v, char *ascii)
{
    if (v == GP8_CELL_BOX)
        return TEXT_BOX;
    if (v >= 0x20 && v <= 0x7E) {
        ascii[0] = (char)v;
        ascii[1] = 0;
        return ascii;
    }
    if (v == 0x1A)
        return TEXT_ARROW;
    if (d->defined[v]) {
        if (!d->builtin[v])
            return TEXT_CUSTOM;
        for (size_t i = 0; i < NSYMBOLS; i++)
            if (symbols[i].code == v)
                return symbols[i].utf8;
    }
    return TEXT_BOX;
}

void gp8_display_row(const gp8_display *d, int r, char *buf)
{
    char ascii[2];
    buf[0] = 0;
    for (int c = 0; c < GP8_LCD_COLS; c++)
        strcat(buf, cell_text(d, d->cells[r][c], ascii));
}

/* ---- registers (section 9.4, bank 127 offsets 0x00-0x0F) --------------- */

uint8_t display_register_read(const gp8_display *d, uint8_t reg)
{
    switch (reg) {
    case 0x00: return d->graphics;
    case 0x01: return 0x80;                 /* display ready */
    case 0x02: return 0x00;
    default:   return 0xFF;
    }
}

void display_register_write(gp8_display *d, uint8_t reg, uint8_t value)
{
    if (reg == 0x00)
        d->graphics = value & 1;
    else if (reg == 0x02)
        memset(d->fb, 0, GP8_FB_SIZE);
}

/* ---- the controller (section 10) --------------------------------------- */

static void log_byte(gp8_display *d, uint8_t b)
{
    if (d->log_len == d->log_cap) {
        size_t cap = d->log_cap ? 2 * d->log_cap : 4096;
        uint8_t *p = realloc(d->log, cap);
        if (!p)
            return;                         /* the log is only a convenience */
        d->log = p;
        d->log_cap = cap;
    }
    d->log[d->log_len++] = b;
}

/* Take the oldest queued byte, if any: process it and start its busy time. */
static void take(gp8_display *d, gp8_queue *out)
{
    int b = queue_pop(out);
    if (b < 0)
        return;
    write_byte(d, (uint8_t)b);
    log_byte(d, b);
    d->busy = b == 0x0C ? GP8_T_CLEAR : GP8_T_CHAR;
}

void display_cycle(gp8_display *d, gp8_queue *out)
{
    if (d->busy == 0)
        take(d, out);           /* idle: the byte's time starts this cycle */
    if (d->busy > 0 && --d->busy == 0)
        take(d, out);           /* done: the next byte starts at the boundary */
}

void display_clear_output(gp8_display *d)
{
    clear_text(d);
    d->busy = GP8_T_CLEAR;
}

/* ---- reset and power-on (section 11) ----------------------------------- */

void display_reset(gp8_display *d)
{
    d->graphics = false;
}

void display_power_on(gp8_display *d)
{
    memset(d->defined, 0, sizeof d->defined);
    memset(d->builtin, 0, sizeof d->builtin);
    memset(d->glyph, 0, sizeof d->glyph);
    for (size_t i = 0; i < NSYMBOLS; i++)
        d->defined[symbols[i].code] = d->builtin[symbols[i].code] = true;
    d->cursor_mode = 0;
    d->bells = 0;
    memset(d->fb, 0, GP8_FB_SIZE);
    d->graphics = false;
    clear_text(d);
    d->busy = 0;                /* the controller starts idle (section 11) */
}
