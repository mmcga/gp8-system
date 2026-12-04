/* devices.h - what the bus sees of each device. */
#ifndef GP8_DEVICES_H
#define GP8_DEVICES_H

#include "gp8.h"

/* Byte queues (bus.c). queue_pop returns -1 when the queue is empty. */
bool queue_push(gp8_queue *q, uint8_t b);
int queue_pop(gp8_queue *q);
void queue_clear(gp8_queue *q);

/* The display (display.c; sections 9.2, 9.3, 10). Its registers are bank
 * 127 offsets 0x00-0x0F. */
void display_power_on(gp8_display *d);
void display_reset(gp8_display *d);
void display_clear_output(gp8_display *d);  /* CLO */
void display_cycle(gp8_display *d, gp8_queue *out);
uint8_t display_register_read(const gp8_display *d, uint8_t reg);
void display_register_write(gp8_display *d, uint8_t reg, uint8_t value);

/* The media unit (media.c; sections 8, 9.4): the other bank 127 offsets. */
void media_power_on(gp8_media *md);
void media_reset(gp8_media *md);
void media_cycle(gp8_media *md);
uint8_t media_register_read(gp8_media *md, uint8_t reg);
void media_register_write(gp8_media *md, uint8_t reg, uint8_t value);
bool media_irq_requested(const gp8_media *md);
void media_irq_acknowledge(gp8_media *md);
void media_irq_return(gp8_media *md);

#endif
