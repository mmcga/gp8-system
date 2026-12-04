/* bus.h - what the CPU sees of the rest of the machine.
 *
 * cpu.c owns the registers, the code RAM and the stack. Everything else it
 * reaches through these calls, which bus.c implements.
 */
#ifndef GP8_BUS_H
#define GP8_BUS_H

#include "gp8.h"

/* Scratch RAM through BANK, including the framebuffer and the media
 * registers (section 3.3). */
uint8_t bus_ram_read(gp8 *m, uint8_t addr);
void bus_ram_write(gp8 *m, uint8_t addr, uint8_t value);

/* The console queues (section 6.7). bus_input returns -1 when empty;
 * bus_output returns false when full. */
int bus_input(gp8 *m);
bool bus_output(gp8 *m, uint8_t byte);
bool bus_input_empty(const gp8 *m);
bool bus_output_full(const gp8 *m);
void bus_clear_input(gp8 *m);
void bus_clear_output(gp8 *m);

/* The flash (section 6.6). addr is PAGE || X || Y. Page-0 writes also
 * update the code RAM. */
uint8_t bus_flash_read(const gp8 *m, uint32_t addr);
void bus_flash_program(gp8 *m, uint32_t addr, uint8_t data);
void bus_flash_erase(gp8 *m, uint32_t addr);
bool bus_flash_busy(const gp8 *m);

/* The tick interrupt (section 8). */
bool bus_irq_requested(const gp8 *m);
void bus_irq_acknowledge(gp8 *m);           /* entry: enable and pending off */
void bus_irq_return(gp8 *m);                /* RTI: enable on */

/* Advance every device by one cycle (section 10). */
void bus_cycle(gp8 *m);

/* What reset does to the devices (section 11). */
void bus_reset(gp8 *m);

#endif
