/* media.c - the media unit: millisecond timer, tick interrupt and sound
 * registers (spec/isa.md sections 8 and 9.4; bank 127 offsets 0x10-0x7F).
 *
 * It keeps the registers' state; it does not produce sound. There is no
 * MIDI device, so nothing is ever received and bytes sent are discarded.
 */
#include "devices.h"

static void synth_reset(gp8_media *md)
{
    for (int v = 0; v < 4; v++) {
        md->voice_step[v] = 0;
        md->voice_config[v] = 0;
        md->decay_mode[v] = 1;
    }
    md->synth_staged = 0;
}

void media_reset(gp8_media *md)
{
    md->tick_period = 0;                    /* the tick stops */
    md->irq_enable = md->irq_pending = false;
    md->control = 0;                        /* sound off */
    synth_reset(md);
}

void media_power_on(gp8_media *md)
{
    md->t = 0;
    md->timer_high = 0;
    md->divisor = 500;
    md->divisor_low = 0xF4;
    md->volume = 48;
    md->pcm = 128;
    media_reset(md);
}

/* Section 10: time advances, and the tick sets pending on every Pth
 * millisecond edge after the period was written. */
void media_cycle(gp8_media *md)
{
    md->t++;
    if (md->tick_period && md->t == md->tick_next) {
        md->irq_pending = true;
        md->tick_next += (uint64_t)md->tick_period * 1000;
    }
}

bool media_irq_requested(const gp8_media *md)
{
    return md->irq_enable && md->irq_pending;
}

void media_irq_acknowledge(gp8_media *md)
{
    md->irq_enable = md->irq_pending = false;
}

void media_irq_return(gp8_media *md)
{
    md->irq_enable = true;
}

uint8_t media_register_read(gp8_media *md, uint8_t reg)
{
    if (reg >= 0x40 && reg < 0x60) {        /* synthesizer voices */
        int v = (reg - 0x40) >> 3;
        switch (reg & 7) {
        case 0: return md->voice_step[v] & 0xFF;
        case 1: return (md->voice_step[v] >> 8) & 0xFF;
        case 2: return md->voice_step[v] >> 16;
        case 3: return md->voice_config[v];
        case 4: return md->decay_mode[v];
        default: return 0xFF;
        }
    }
    switch (reg) {
    case 0x10: return md->control;
    case 0x11: return md->divisor & 0xFF;
    case 0x12: return md->divisor >> 8;
    case 0x13: return md->volume;
    case 0x14: return md->pcm;
    case 0x20: return 0x82;                 /* MIDI status: nothing received */
    case 0x21: return 0xFF;                 /* MIDI data: none */
    case 0x28: {                            /* timer: latch the high byte */
        uint16_t ms = (uint16_t)(md->t / 1000);
        md->timer_high = ms >> 8;
        return ms & 0xFF;
    }
    case 0x29: return md->timer_high;
    case 0x2A: return md->tick_period;
    case 0x2B: return (uint8_t)(md->irq_pending << 1 | md->irq_enable);
    case 0x7E: return 0x07;                 /* timer, MIDI, synthesizer */
    case 0x7F: return 0xA1;                 /* feature ID */
    default:   return 0xFF;
    }
}

void media_register_write(gp8_media *md, uint8_t reg, uint8_t value)
{
    if (reg >= 0x40 && reg < 0x60) {
        int v = (reg - 0x40) >> 3;
        switch (reg & 7) {
        case 0: md->synth_staged = (md->synth_staged & 0xFF00) | value; break;
        case 1: md->synth_staged = (uint16_t)(value << 8 | (md->synth_staged & 0xFF)); break;
        case 2: md->voice_step[v] = (uint32_t)value << 16 | md->synth_staged; break;
        case 3: md->voice_config[v] = value & 0x7F; break;
        case 4: md->decay_mode[v] = value & 3; break;
        }
        return;
    }
    switch (reg) {
    case 0x10: md->control = value & 7; break;
    case 0x11: md->divisor_low = value; break;
    case 0x12: md->divisor = (uint16_t)(value << 8 | md->divisor_low); break;
    case 0x13: md->volume = value & 0x7F; break;
    case 0x14: md->pcm = value; break;
    case 0x2A:                              /* a new period restarts the tick */
        md->tick_period = value;
        md->tick_next = (md->t / 1000 + value) * 1000;
        break;
    case 0x2B:
        md->irq_enable = value & 1;
        if (value & 2)
            md->irq_pending = false;
        break;
    }
}
