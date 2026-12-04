/* gp8.h - GP-8 machine simulator.
 *
 * Implements spec/isa.md cycle for cycle; section numbers in comments refer
 * to it. The CPU (cpu.c) reaches the rest of the machine only through the
 * bus (bus.h, bus.c), which connects the memories, the console queues, the
 * flash, the display (display.c) and the media unit (media.c).
 */
#ifndef GP8_H
#define GP8_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#include "opcodes.h"

#define GP8_CODE_SIZE   0x10000u
#define GP8_FLASH_SIZE  0x80000u
#define GP8_SECTOR_SIZE 0x1000u
#define GP8_SRAM_SIZE   8192u
#define GP8_XRAM_SIZE   16384u
#define GP8_FB_SIZE     1024u
#define GP8_STACK_SIZE  8191u
#define GP8_QUEUE_SIZE  256u
#define GP8_IRQ_VECTOR  0x0008u
#define GP8_SYS_VECTOR  0x0080u     /* SYS and user-mode faults (section 12.3) */
#define GP8_USER_BASE   0x6000u     /* user mode fetches from here up (12.2) */

#define GP8_LCD_ROWS 8
#define GP8_LCD_COLS 32

/* Reference timing (section 10), in cycles of 1us. */
#define GP8_T_CHAR    40u
#define GP8_T_CLEAR   1600u
#define GP8_T_PROGRAM 10u
#define GP8_T_ERASE   25000u

enum gp8_state { GP8_FETCH, GP8_EXECUTE, GP8_HALTED, GP8_FAULTED };

enum gp8_fault {
    GP8_F_NONE,
    GP8_F_POP_EMPTY,   /* F01 */
    GP8_F_PSH_FULL,    /* F02 */
    GP8_F_WRITE_PROT,  /* F03 */
    GP8_F_BAD_OPCODE,  /* F04 */
    GP8_F_BAD_STATE,   /* F05, reserved */
    GP8_F_USER_WRITE,  /* F06: user mode, a write outside the map */
    GP8_F_USER_READ,   /* F07: user mode, a read outside the map */
    GP8_F_USER_FETCH,  /* F08: user mode, a fetch outside the application area */
    GP8_F_USER_PRIV    /* F09: user mode, a kernel-only instruction */
};

typedef struct {
    uint8_t buf[GP8_QUEUE_SIZE];
    uint32_t head, count;
} gp8_queue;

/* The display (sections 9.2, 9.3, 10). A cell holds the byte it shows, or
 * the box. */
#define GP8_CELL_BOX 0x100u

enum gp8_pending { GP8_PEND_NONE, GP8_PEND_WRAP, GP8_PEND_NEWLINE };

typedef struct {
    /* Text grid and glyphs */
    uint16_t cells[GP8_LCD_ROWS][GP8_LCD_COLS];
    int row, col;
    int pending;            /* enum gp8_pending */
    bool in_escape;
    uint8_t esc[10];
    int esc_len;
    bool defined[256];      /* the glyph table: codes that have a glyph */
    bool builtin[256];      /* the glyph is still the built-in symbol */
    uint8_t glyph[256][8];  /* glyphs defined with ESC D */
    uint8_t cursor_mode;    /* ESC C flags */
    uint32_t bells;
    /* Framebuffer */
    bool graphics;          /* the framebuffer is shown instead of the grid */
    uint8_t fb[GP8_FB_SIZE];
    /* Controller */
    uint32_t busy;          /* cycles until it takes the next byte */
    uint8_t *log;           /* every byte it has processed */
    size_t log_len, log_cap;
} gp8_display;

/* The media unit: timer, tick, sound registers (sections 8, 9.4). */
typedef struct {
    uint64_t t;             /* microseconds since power-on (section 10) */
    uint8_t timer_high;
    uint8_t tick_period;
    uint64_t tick_next;
    bool irq_enable, irq_pending;
    uint8_t control, divisor_low, volume, pcm;
    uint16_t divisor;
    uint32_t voice_step[4];
    uint8_t voice_config[4], decay_mode[4];
    uint16_t synth_staged;
} gp8_media;

typedef struct gp8 {
    /* Architectural state (section 2) */
    uint8_t acc[2];         /* acc[0] = A, acc[1] = B */
    uint8_t sel;
    uint16_t pc;
    uint8_t ir;
    uint16_t sp;            /* the current mode's stack depth */
    uint16_t osp;           /* the other mode's (the user stack's in kernel mode) */
    uint8_t lat, bank, page, ssel, spage;
    uint8_t mode, imode, smode;     /* 0 kernel, 1 user (section 12) */
    uint16_t epc, faddr;
    uint8_t cause;
    uint16_t ipc;           /* address of the current instruction (for EPC) */
    uint8_t state;          /* enum gp8_state */
    uint8_t fault;          /* enum gp8_fault */
    bool wait, spw;
    bool write_enable;      /* the front-panel WRITE switch */

    /* Memories (section 3) */
    uint8_t code[GP8_CODE_SIZE];
    uint8_t flash[GP8_FLASH_SIZE];
    uint32_t flash_busy;
    uint8_t stacks[2][GP8_STACK_SIZE];  /* the kernel's and the user's */
    uint8_t *stack, *ostack;            /* the current mode's, the other's */
    uint8_t sram[GP8_SRAM_SIZE];
    uint8_t xram[GP8_XRAM_SIZE];

    /* Console (sections 6.7, 9.1) */
    gp8_queue in, out;
    uint8_t entry;          /* keypad entry and how many digits it has */
    int entry_digits;

    gp8_display display;
    gp8_media media;

    uint64_t instructions;  /* completed instructions */
    uint64_t programs;      /* flash bytes programmed (SPM), for tools */
    FILE *flash_log;        /* if set, each SPM and SER is logged here */
} gp8;

/* A new machine: erased flash, zeroed RAM, WRITE on, the CPU reset. It is
 * the power-on state, except that the display controller starts idle. */
gp8 *gp8_new(void);
void gp8_free(gp8 *m);
/* Program the flash as an external programmer does: erase it, write data at
 * flash address 0 (at most 512KiB), and reload the code RAM from page 0. */
void gp8_load(gp8 *m, const uint8_t *data, size_t len);
/* Power-on (section 11). fill supplies every SRAM, XRAM and stack byte;
 * NULL fills with zeros. */
void gp8_power_on(gp8 *m, uint8_t (*fill)(void *), void *ctx);
void gp8_reset(gp8 *m);

/* One cycle (section 5). Returns true if it completed an instruction; a
 * halted or faulted machine takes no cycle and returns false. */
bool gp8_cycle(gp8 *m);
bool gp8_stopped(const gp8 *m);
bool gp8_waiting_for_input(const gp8 *m);
/* RUN or STEP after HLT: continue with the next instruction. */
void gp8_resume(gp8 *m);

/* Input (section 9.1). */
bool gp8_input(gp8 *m, uint8_t byte);       /* false when the queue is full */
void gp8_key(gp8 *m, int digit);             /* hex keypad 0-F */
bool gp8_enter(gp8 *m);                      /* ENTER */
void gp8_clear_input(gp8 *m);                /* CLEAR INPUT */

/* Let the display controller process everything queued, with the CPU
 * stopped. */
void gp8_drain_output(gp8 *m);

/* Write text row r of the display as UTF-8 into buf, which must hold
 * GP8_LCD_COLS * 3 + 1 bytes. */
void gp8_display_row(const gp8_display *d, int r, char *buf);

/* Write the instruction at addr in the code RAM as text; returns its length
 * in bytes. */
int gp8_disassemble(const gp8 *m, uint16_t addr, char *buf, size_t size);

extern const char *const gp8_state_names[4];
extern const char *const gp8_fault_text[10];

#endif
