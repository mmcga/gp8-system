/* cpu.c - the GP-8 CPU: cycles, instructions, faults, interrupt entry and
 * user mode (spec/isa.md sections 5 to 8 and 12).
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

const char *const gp8_fault_text[10] = {
    "no fault",
    "POP on empty stack",
    "PSH on full stack",
    "SPM/SER refused: WRITE switch off, or address in 0x0000-0x0FFF of page 0; SCM below 0x1000",
    "invalid opcode",
    "illegal controller state",
    "user mode: write outside the user-mode map",
    "user mode: read outside the user-mode map",
    "user mode: fetch outside the application area",
    "user mode: kernel-only instruction",
};

/* ---- modes, faults and waits -------------------------------------------- */

/* The current mode's stack is stack/sp; switching modes swaps in the other
 * one (section 3.2). */
static void switch_mode(gp8 *m, uint8_t mode)
{
    if (mode == m->mode)
        return;
    uint8_t *s = m->stack;
    m->stack = m->ostack;
    m->ostack = s;
    uint16_t p = m->sp;
    m->sp = m->osp;
    m->osp = p;
    m->mode = mode;
}

/* Section 12.3: a fault in user mode enters the kernel at 0x0080, and
 * changes nothing else. */
static void user_fault(gp8 *m, uint8_t code, uint16_t faddr)
{
    m->epc = m->ipc;
    m->faddr = faddr;
    m->cause = code;
    m->smode = 1;
    switch_mode(m, 0);
    m->pc = GP8_SYS_VECTOR;
    m->state = GP8_FETCH;
    m->wait = false;
}

/* Section 7: in kernel mode every instruction that can fault is one byte
 * long, so stepping PC back leaves it on the faulting instruction. */
static void fault_at(gp8 *m, uint8_t code, uint16_t faddr)
{
    if (m->mode) {
        user_fault(m, code, faddr);
        return;
    }
    m->fault = code;
    m->state = GP8_FAULTED;
    m->pc--;
}

static void fault(gp8 *m, uint8_t code)
{
    fault_at(m, code, 0);
}

/* An operand byte, CODE[PC++]; in user mode only from the application area
 * (12.2). Returns false after a fault. */
static bool operand(gp8 *m, uint8_t *v)
{
    if (m->mode && m->pc < GP8_USER_BASE) {
        fault_at(m, GP8_F_USER_FETCH, m->pc);
        return false;
    }
    *v = m->code[m->pc++];
    return true;
}

/* Section 12.2: may user mode read (or write) RAM[a] through BANK? */
static bool user_ram_ok(const gp8 *m, uint8_t a, bool write)
{
    unsigned c;
    if (a < 0x80) {
        c = a;
    } else if (m->bank == 1) {
        c = a - 0x80u;                      /* bank 1 shows the common area */
    } else {
        if ((m->bank >= 56 && m->bank <= 63) || m->bank == 255)
            return false;                   /* the kernel's banks */
        return !(write && m->bank == 127 && (a == 0xAA || a == 0xAB));
    }
    return !(write && c >= 0x76);           /* the private ABI cells */
}

/* Check a RAM access in user mode; false after a fault. */
static bool ram_check(gp8 *m, uint8_t a, bool write)
{
    if (!m->mode || user_ram_ok(m, a, write))
        return true;
    fault_at(m, write ? GP8_F_USER_WRITE : GP8_F_USER_READ, (uint16_t)(m->bank << 8 | a));
    return false;
}

/* GSR and SSR (6.8). They run in kernel mode, so the user stack is the
 * other stack. */
static void gsr(gp8 *m, uint8_t *X, uint8_t r)
{
    switch (r) {
    case 0: *X = m->cause; break;
    case 1: *X = m->epc & 0xFF; break;
    case 2: *X = m->epc >> 8; break;
    case 3: *X = m->faddr & 0xFF; break;
    case 4: *X = m->faddr >> 8; break;
    case 5: *X = m->smode; break;
    case 6: *X = m->osp & 0xFF; break;
    case 7: *X = m->osp >> 8; break;
    case 8:
        if (m->osp == 0) fault(m, GP8_F_POP_EMPTY);
        else *X = m->ostack[--m->osp];
        break;
    default: *X = 0; break;
    }
}

static void ssr(gp8 *m, uint8_t x, uint8_t r)
{
    switch (r) {
    case 0: m->cause = x; break;
    case 1: m->epc = (uint16_t)((m->epc & 0xFF00) | x); break;
    case 2: m->epc = (uint16_t)((m->epc & 0x00FF) | x << 8); break;
    case 3: m->faddr = (uint16_t)((m->faddr & 0xFF00) | x); break;
    case 4: m->faddr = (uint16_t)((m->faddr & 0x00FF) | x << 8); break;
    case 5: m->smode = x & 1; break;
    case 6: m->osp = (uint16_t)((m->osp & 0x1F00) | x); break;
    case 7: m->osp = (uint16_t)((m->osp & 0x00FF) | (x & 0x1F) << 8); break;
    case 8:
        if (m->osp == GP8_STACK_SIZE) fault(m, GP8_F_PSH_FULL);
        else m->ostack[m->osp++] = x;
        break;
    default: break;
    }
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
    if ((m->mode ? m->osp : m->sp) > GP8_STACK_SIZE - 2) {
        m->fault = GP8_F_PSH_FULL;          /* the kernel stack; PC unchanged */
        m->state = GP8_FAULTED;
        return;
    }
    m->imode = m->mode;
    switch_mode(m, 0);                      /* onto the kernel stack */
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
    uint8_t x = *X, y = *Y, v;
    uint16_t xy = (uint16_t)(x << 8 | y);
    int b;

    switch (m->ir) {
    /* Data movement (6.1) */
    case LDX: if (operand(m, &v)) *X = v; break;
    case LDY: if (operand(m, &v)) *Y = v; break;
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
    case CAL:
        if (m->sp > GP8_STACK_SIZE - 2) {
            fault(m, GP8_F_PSH_FULL);
        } else {
            m->stack[m->sp++] = m->pc >> 8;
            m->stack[m->sp++] = m->pc & 0xFF;
            m->pc = (uint16_t)(x << 8 | y);
        }
        break;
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
        if (m->mode) {
            fault(m, GP8_F_USER_PRIV);
        } else if (m->sp < 2) {
            fault(m, GP8_F_POP_EMPTY);
        } else {
            m->lat = m->stack[--m->sp];
            m->pc = (uint16_t)(m->stack[--m->sp] << 8 | m->lat);
            m->sel = m->ssel;
            m->page = m->spage;
            switch_mode(m, m->imode);
            bus_irq_return(m);
        }
        break;
    case HLT:
        if (m->mode) fault(m, GP8_F_USER_PRIV);
        else m->state = GP8_HALTED;
        break;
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
    case LDR: if (operand(m, &v) && ram_check(m, v, false)) *X = bus_ram_read(m, v); break;
    case RDX: if (ram_check(m, x, false)) *X = bus_ram_read(m, x); break;
    case REA: if (ram_check(m, y, false)) *X = bus_ram_read(m, y); break;
    case WRI: if (ram_check(m, y, true)) bus_ram_write(m, y, x); break;
    case SBK: m->bank = x; break;
    case GBK: *X = m->bank; break;

    /* Code RAM and flash (6.6) */
    case SPG: m->page = x & 7; break;
    case LPM:
        if (m->mode && (m->page == 0 ? xy < GP8_USER_BASE : m->page != 7))
            fault_at(m, GP8_F_USER_READ, xy);
        else
            *X = bus_flash_read(m, (uint32_t)m->page << 16 | xy);
        break;
    case SPM: case SER:
        if (m->mode) fault(m, GP8_F_USER_PRIV);
        else flash_write(m, x, y);
        break;
    case SCM:
        if (m->mode && xy < GP8_USER_BASE) fault_at(m, GP8_F_USER_WRITE, xy);
        else if (m->sp == 0) fault(m, GP8_F_POP_EMPTY);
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

    /* Modes (6.8, 12.3) */
    case SYS:
        if (operand(m, &v)) {
            m->epc = m->pc;
            m->smode = m->mode;
            switch_mode(m, 0);
            m->cause = (uint8_t)(0x80 | (v & 0x7F));
            m->pc = GP8_SYS_VECTOR;
        }
        break;
    case RTE:
        if (m->mode) {
            fault(m, GP8_F_USER_PRIV);
        } else {
            m->pc = m->epc;
            switch_mode(m, m->smode);
        }
        break;
    case GSR:
        if (m->mode) fault(m, GP8_F_USER_PRIV);
        else gsr(m, X, y);
        break;
    case SSR:
        if (m->mode) fault(m, GP8_F_USER_PRIV);
        else ssr(m, x, y);
        break;

    default: fault(m, GP8_F_BAD_OPCODE); break;  /* 0x42-0xFF */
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
        m->ipc = m->pc;
        if (m->mode && m->pc < GP8_USER_BASE) {     /* 12.2 */
            user_fault(m, GP8_F_USER_FETCH, m->pc);
        } else {
            m->ir = m->code[m->pc++];
            execute(m);
        }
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
    switch_mode(m, 0);
    m->sp = m->osp = 0;
    m->imode = m->smode = 0;
    m->epc = m->faddr = 0;
    m->cause = 0;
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
