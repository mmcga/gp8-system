/* bus.c - connects the CPU to everything else: the scratch RAM map, the
 * console queues and keypad, the flash, and the display and media unit
 * (spec/isa.md sections 3, 6.6, 6.7, 8 to 11).
 */
#include "bus.h"
#include "devices.h"

#include <stdlib.h>
#include <string.h>

/* ---- byte queues ------------------------------------------------------- */

bool queue_push(gp8_queue *q, uint8_t b)
{
    if (q->count == GP8_QUEUE_SIZE)
        return false;
    q->buf[(q->head + q->count++) % GP8_QUEUE_SIZE] = b;
    return true;
}

int queue_pop(gp8_queue *q)
{
    if (q->count == 0)
        return -1;
    uint8_t b = q->buf[q->head];
    q->head = (q->head + 1) % GP8_QUEUE_SIZE;
    q->count--;
    return b;
}

void queue_clear(gp8_queue *q)
{
    q->head = q->count = 0;
}

/* ---- console (sections 6.7, 9.1) --------------------------------------- */

int bus_input(gp8 *m) { return queue_pop(&m->in); }
bool bus_output(gp8 *m, uint8_t b) { return queue_push(&m->out, b); }
bool bus_input_empty(const gp8 *m) { return m->in.count == 0; }
bool bus_output_full(const gp8 *m) { return m->out.count == GP8_QUEUE_SIZE; }
void bus_clear_input(gp8 *m) { queue_clear(&m->in); }

void bus_clear_output(gp8 *m)
{
    queue_clear(&m->out);
    display_clear_output(&m->display);
}

bool gp8_input(gp8 *m, uint8_t byte)
{
    return queue_push(&m->in, byte);
}

void gp8_key(gp8 *m, int digit)
{
    m->entry = (uint8_t)(m->entry << 4 | (digit & 0xF));
    if (m->entry_digits < 2)
        m->entry_digits++;
}

bool gp8_enter(gp8 *m)
{
    if (m->entry_digits == 0 || !queue_push(&m->in, m->entry))
        return false;
    gp8_clear_input(m);
    return true;
}

void gp8_clear_input(gp8 *m)
{
    m->entry = 0;
    m->entry_digits = 0;
}

void gp8_drain_output(gp8 *m)
{
    while (m->display.busy > 0 || m->out.count > 0)
        display_cycle(&m->display, &m->out);
}

/* ---- flash (section 6.6) ----------------------------------------------- */

uint8_t bus_flash_read(const gp8 *m, uint32_t addr)
{
    return addr < GP8_CODE_SIZE ? m->code[addr] : m->flash[addr];
}

void bus_flash_program(gp8 *m, uint32_t addr, uint8_t data)
{
    m->flash[addr] &= data;                 /* programming only clears bits */
    m->programs++;
    if (m->flash_log)
        fprintf(m->flash_log, "P %05X %02X\n", (unsigned)addr, data);
    if (addr < GP8_CODE_SIZE)
        m->code[addr] = m->flash[addr];
    m->flash_busy = GP8_T_PROGRAM;
}

void bus_flash_erase(gp8 *m, uint32_t addr)
{
    uint32_t base = addr & ~(GP8_SECTOR_SIZE - 1);
    memset(m->flash + base, 0xFF, GP8_SECTOR_SIZE);
    if (m->flash_log)
        fprintf(m->flash_log, "E %05X\n", (unsigned)base);
    if (base < GP8_CODE_SIZE)
        memset(m->code + base, 0xFF, GP8_SECTOR_SIZE);
    m->flash_busy = GP8_T_ERASE;
}

bool bus_flash_busy(const gp8 *m)
{
    return m->flash_busy > 0;
}

/* ---- the tick interrupt (section 8) ------------------------------------ */

bool bus_irq_requested(const gp8 *m) { return media_irq_requested(&m->media); }
void bus_irq_acknowledge(gp8 *m) { media_irq_acknowledge(&m->media); }
void bus_irq_return(gp8 *m) { media_irq_return(&m->media); }

/* ---- scratch RAM (section 3.3) ----------------------------------------- */

/* Bank 127: offsets 0x00-0x0F belong to the display, the rest to the media
 * unit. */
static uint8_t register_read(gp8 *m, uint8_t reg)
{
    return reg < 0x10 ? display_register_read(&m->display, reg)
                      : media_register_read(&m->media, reg);
}

static void register_write(gp8 *m, uint8_t reg, uint8_t value)
{
    if (reg < 0x10)
        display_register_write(&m->display, reg, value);
    else
        media_register_write(&m->media, reg, value);
}

uint8_t bus_ram_read(gp8 *m, uint8_t a)
{
    uint8_t bank = m->bank, off = a & 0x7F;
    if (a < 0x80)    return m->sram[a];
    if (bank < 64)   return m->sram[(bank ^ 1) << 7 | off];
    if (bank >= 128) return m->xram[((bank ^ 1) & 0x7F) << 7 | off];
    if (bank < 72)   return m->display.fb[(bank - 64) << 7 | off];
    if (bank == 127) return register_read(m, off);
    return 0xFF;
}

void bus_ram_write(gp8 *m, uint8_t a, uint8_t value)
{
    uint8_t bank = m->bank, off = a & 0x7F;
    if (a < 0x80)         m->sram[a] = value;
    else if (bank < 64)   m->sram[(bank ^ 1) << 7 | off] = value;
    else if (bank >= 128) m->xram[((bank ^ 1) & 0x7F) << 7 | off] = value;
    else if (bank < 72)   m->display.fb[(bank - 64) << 7 | off] = value;
    else if (bank == 127) register_write(m, off, value);
}

/* ---- one cycle of the devices (section 10) ----------------------------- */

void bus_cycle(gp8 *m)
{
    display_cycle(&m->display, &m->out);
    if (m->flash_busy > 0)
        m->flash_busy--;
    media_cycle(&m->media);
}

/* ---- reset, power-on and loading (section 11) -------------------------- */

void bus_reset(gp8 *m)
{
    display_reset(&m->display);
    media_reset(&m->media);
}

void gp8_power_on(gp8 *m, uint8_t (*fill)(void *), void *ctx)
{
    for (size_t i = 0; i < GP8_SRAM_SIZE; i++)
        m->sram[i] = fill ? fill(ctx) : 0;
    for (size_t i = 0; i < GP8_STACK_SIZE; i++)
        m->stacks[0][i] = fill ? fill(ctx) : 0;
    for (size_t i = 0; i < GP8_XRAM_SIZE; i++)
        m->xram[i] = fill ? fill(ctx) : 0;
    /* The user stack last, so a seed fills the other memories as it did
     * before there were two stacks. */
    for (size_t i = 0; i < GP8_STACK_SIZE; i++)
        m->stacks[1][i] = fill ? fill(ctx) : 0;
    memcpy(m->code, m->flash, GP8_CODE_SIZE);
    m->flash_busy = 0;
    queue_clear(&m->in);
    queue_clear(&m->out);
    gp8_clear_input(m);
    display_power_on(&m->display);
    media_power_on(&m->media);
    m->instructions = 0;
    gp8_reset(m);
}

gp8 *gp8_new(void)
{
    gp8 *m = calloc(1, sizeof *m);
    if (!m)
        return NULL;
    m->stack = m->stacks[0];                /* kernel mode */
    m->ostack = m->stacks[1];
    memset(m->flash, 0xFF, GP8_FLASH_SIZE);
    m->write_enable = true;
    gp8_power_on(m, NULL, NULL);
    m->display.busy = 0;                    /* the display starts idle */
    return m;
}

void gp8_free(gp8 *m)
{
    if (m) {
        free(m->display.log);
        free(m);
    }
}

void gp8_load(gp8 *m, const uint8_t *data, size_t len)
{
    memset(m->flash, 0xFF, GP8_FLASH_SIZE);
    memcpy(m->flash, data, len < GP8_FLASH_SIZE ? len : GP8_FLASH_SIZE);
    memcpy(m->code, m->flash, GP8_CODE_SIZE);
}
