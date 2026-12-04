/* cpu.c - the GP-8 CPU: cycles, instructions, faults and interrupt entry
 * (spec/isa.md sections 5 to 8).
 */
#include "bus.h"

#include <stdio.h>

/* Opcodes by mnemonic, so the cases below read like the spec's tables. */
enum {
#define OP(code, name, len) name = code,
    GP8_OPCODES(OP)
#undef OP
};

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

const char *const gp8_state_names[4] = {"FETCH", "EXECUTE", "HALTED", "FAULTED"};

const char *const gp8_fault_text[6] = {
    "no fault",
    "POP on empty stack",
    "PSH on full stack",
    "SPM/SER refused: WRITE switch off, or address in 0x0000-0x0FFF of page 0; SCM below 0x1000",
    "invalid opcode",
    "illegal controller state",
};

/* ---- faults and waits -------------------------------------------------- */

/* Section 7: every instruction that can fault is one byte long, so stepping
 * PC back leaves it on the faulting instruction. */
static void fault(gp8 *m, uint8_t code)
{
    m->fault = code;
    m->state = GP8_FAULTED;
    m->pc--;
}

/* The instruction cannot finish yet: run it again next cycle. */
static void stall(gp8 *m)
{
    m->wait = true;
    m->state = GP8_EXECUTE;
}

/* ---- interrupts (section 8) -------------------------------------------- */

static bool interrupt_due(const gp8 *m)
{
    if (!bus_irq_requested(m) || m->ir == PLL || m->ir == RTI)
        return false;
    if (m->state == GP8_FETCH)
        return true;
    if (m->state != GP8_EXECUTE || !m->wait || m->spw)
        return false;
    if (m->ir == INP)
        return bus_input_empty(m);
    return m->ir == OUT && bus_output_full(m);
}

static void enter_interrupt(gp8 *m)
{
    if (m->state == GP8_EXECUTE) {          /* abandon the waiting INP or OUT */
        m->pc--;
        m->wait = false;
        m->state = GP8_FETCH;
    }
    if (m->sp > GP8_STACK_SIZE - 2) {
        m->fault = GP8_F_PSH_FULL;          /* PC unchanged */
        m->state = GP8_FAULTED;
        return;
    }
    m->stack[m->sp++] = m->pc >> 8;
    m->stack[m->sp++] = m->pc & 0xFF;
    m->ssel = m->sel;
    m->spage = m->page;
    m->sel = 0;
    m->page = 0;
    bus_irq_acknowledge(m);
    m->pc = GP8_IRQ_VECTOR;
}

/* ---- instructions (section 6) ------------------------------------------ */

/* SPM and SER (section 6.6): checks and the write in the first cycle, then
 * wait for the flash. */
static void flash_write(gp8 *m, uint8_t x, uint8_t y)
{
    if (m->spw) {
        if (bus_flash_busy(m))
            m->state = GP8_EXECUTE;
        else
            m->spw = m->wait = false;
        return;
    }
    if (m->ir == SPM && m->sp == 0) {
        fault(m, GP8_F_POP_EMPTY);
        return;
    }
    if (!m->write_enable || (m->page == 0 && x < 0x10)) {
        fault(m, GP8_F_WRITE_PROT);
        return;
    }
    uint32_t addr = (uint32_t)m->page << 16 | (uint32_t)x << 8 | y;
    if (m->ir == SPM)
        bus_flash_program(m, addr, m->stack[--m->sp]);
    else
        bus_flash_erase(m, addr);
    m->spw = true;
    stall(m);
}

static void execute(gp8 *m)
{
    uint8_t *X = &m->acc[m->sel], *Y = &m->acc[m->sel ^ 1];
    uint8_t x = *X, y = *Y;
    int b;

    switch (m->ir) {
    /* Data movement (6.1) */
    case LDX: *X = m->code[m->pc++]; break;
    case LDY: *Y = m->code[m->pc++]; break;
    case CLR: *X = 0; break;
    case CPY: *X = y; break;
    case LDA: *X = m->acc[0]; break;
    case XCH: b = m->acc[0]; m->acc[0] = m->acc[1]; m->acc[1] = (uint8_t)b; break;
    case SEL: m->sel ^= 1; break;

    /* Arithmetic and logic (6.2) */
    case ADD: *X = x + y; break;
    case SUB: *X = x - y; break;
    case INC: *X = x + 1; break;
    case DEC: *X = x - 1; break;
    case DBL: *X = (uint8_t)(x << 1); break;
    case SHR: *X = x >> 1; break;
    case ROL: *X = (uint8_t)(x << 1 | x >> 7); break;
    case ROR: *X = (uint8_t)(x >> 1 | x << 7); break;
    case SWN: *X = (uint8_t)(x << 4 | x >> 4); break;
    case AND: *X = x & y; break;
    case BOR: *X = x | y; break;
    case XOR: *X = x ^ y; break;
    case NOT: *X = x ^ 0xFF; break;
    case BTS: *X = x & 1; break;
    case EQU: *X = x == y; break;
    case LTU: *X = x < y; break;

    /* Control flow (6.3) */
    case JMP: m->pc += (int8_t)x; break;
    case JZ:  if (x == 0) m->pc += (int8_t)y; break;
    case JNZ: if (x != 0) m->pc += (int8_t)y; break;
    case GTO: m->pc = (uint16_t)(x << 8 | y); break;
    case SKZ: if (x == 0) m->pc++; break;
    case SKN: if (x != 0) m->pc++; break;
    case PCL: *X = m->pc & 0xFF; break;
    case PCH: *X = m->pc >> 8; break;
    case PLL:
        if (m->sp == 0) fault(m, GP8_F_POP_EMPTY);
        else m->lat = m->stack[--m->sp];
        break;
    case PPC:
        if (m->sp == 0) fault(m, GP8_F_POP_EMPTY);
        else m->pc = (uint16_t)(m->stack[--m->sp] << 8 | m->lat);
        break;
    case RTI:
        if (m->sp < 2) {
            fault(m, GP8_F_POP_EMPTY);
        } else {
            m->lat = m->stack[--m->sp];
            m->pc = (uint16_t)(m->stack[--m->sp] << 8 | m->lat);
            m->sel = m->ssel;
            m->page = m->spage;
            bus_irq_return(m);
        }
        break;
    case HLT: m->state = GP8_HALTED; break;
    case NOP: break;

    /* Stack (6.4) */
    case PSH:
        if (m->sp == GP8_STACK_SIZE) fault(m, GP8_F_PSH_FULL);
        else m->stack[m->sp++] = x;
        break;
    case POP:
        if (m->sp == 0) fault(m, GP8_F_POP_EMPTY);
        else *X = m->stack[--m->sp];
        break;
    case PEK: if (m->sp) *X = m->stack[m->sp - 1]; break;
    case EMP: m->sp = 0; break;
    case SEM: *X = m->sp == 0; break;
    case FUL: *X = m->sp == GP8_STACK_SIZE; break;
    case SPL: *X = m->sp & 0xFF; break;
    case SPH: *X = m->sp >> 8; break;

    /* Scratch RAM (6.5) */
    case LDR: *X = bus_ram_read(m, m->code[m->pc++]); break;
    case RDX: *X = bus_ram_read(m, x); break;
    case REA: *X = bus_ram_read(m, y); break;
    case WRI: bus_ram_write(m, y, x); break;
    case SBK: m->bank = x; break;
    case GBK: *X = m->bank; break;

    /* Code RAM and flash (6.6) */
    case SPG: m->page = x & 7; break;
    case LPM: *X = bus_flash_read(m, (uint32_t)m->page << 16 | (uint32_t)x << 8 | y); break;
    case SPM: case SER: flash_write(m, x, y); break;
    case SCM:
        if (m->sp == 0) fault(m, GP8_F_POP_EMPTY);
        else if (x < 0x10) fault(m, GP8_F_WRITE_PROT);
        else m->code[x << 8 | y] = m->stack[--m->sp];
        break;

    /* Console I/O (6.7) */
    case INP:
        if ((b = bus_input(m)) < 0) stall(m);
        else { *X = (uint8_t)b; m->wait = false; }
        break;
    case OUT:
        if (!bus_output(m, x)) stall(m);
        else m->wait = false;
        break;
    case IEM: *X = bus_input_empty(m); break;
    case OFU: *X = bus_output_full(m); break;
    case CLI: bus_clear_input(m); break;
    case CLO: bus_clear_output(m); break;

    default: fault(m, GP8_F_BAD_OPCODE); break;  /* 0x3D-0xFF */
    }
}

/* ---- the cycle (section 5) --------------------------------------------- */

bool gp8_cycle(gp8 *m)
{
    if (gp8_stopped(m))
        return false;                       /* no cycle takes place */
    if (interrupt_due(m)) {
        enter_interrupt(m);
    } else if (m->state == GP8_FETCH) {
        m->ir = m->code[m->pc++];
        execute(m);
    } else {                                /* retry a waiting instruction */
        m->state = GP8_FETCH;
        execute(m);
    }
    bus_cycle(m);
    if (m->state == GP8_EXECUTE)
        return false;
    m->instructions++;
    return true;
}

void gp8_reset(gp8 *m)
{
    m->acc[0] = m->acc[1] = 0;
    m->sel = 0;
    m->pc = 0;
    m->ir = 0;
    m->sp = 0;
    m->lat = m->bank = m->page = m->ssel = m->spage = 0;
    m->fault = GP8_F_NONE;
    m->state = GP8_FETCH;
    m->wait = m->spw = false;
    bus_reset(m);
}

bool gp8_stopped(const gp8 *m)
{
    return m->state == GP8_HALTED || m->state == GP8_FAULTED;
}

bool gp8_waiting_for_input(const gp8 *m)
{
    return m->wait && m->ir == INP;
}

void gp8_resume(gp8 *m)
{
    if (m->state == GP8_HALTED)
        m->state = GP8_FETCH;
}

int gp8_disassemble(const gp8 *m, uint16_t addr, char *buf, size_t size)
{
    uint8_t op = m->code[addr];
    if (op >= GP8_NUM_OPCODES) {
        snprintf(buf, size, ".db $%02X  ; invalid", op);
        return 1;
    }
    if (length[op] == 2)
        snprintf(buf, size, "%s $%02X", mnemonic[op], m->code[(uint16_t)(addr + 1)]);
    else
        snprintf(buf, size, "%s", mnemonic[op]);
    return length[op];
}
