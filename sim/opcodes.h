/* opcodes.h - the GP-8 opcode table (spec/isa.md section 4).
 *
 * GP8_OPCODES(OP) applies OP(code, mnemonic, length) to every instruction,
 * so the decoder, the mnemonic table and the trace all come from this list.
 */
#ifndef GP8_OPCODES_H
#define GP8_OPCODES_H

#define GP8_OPCODES(OP)                                                     \
    OP(0x00, NOP, 1) OP(0x01, HLT, 1) OP(0x02, SEL, 1) OP(0x03, LDA, 1)     \
    OP(0x04, CLR, 1) OP(0x05, INC, 1) OP(0x06, DEC, 1) OP(0x07, DBL, 1)     \
    OP(0x08, SHR, 1) OP(0x09, NOT, 1) OP(0x0A, BTS, 1) OP(0x0B, SKZ, 1)     \
    OP(0x0C, SKN, 1) OP(0x0D, JMP, 1) OP(0x0E, PSH, 1) OP(0x0F, POP, 1)     \
    OP(0x10, PEK, 1) OP(0x11, EMP, 1) OP(0x12, SEM, 1) OP(0x13, FUL, 1)     \
    OP(0x14, INP, 1) OP(0x15, OUT, 1) OP(0x16, ADD, 1) OP(0x17, SUB, 1)     \
    OP(0x18, IEM, 1) OP(0x19, OFU, 1) OP(0x1A, AND, 1) OP(0x1B, BOR, 1)     \
    OP(0x1C, XOR, 1) OP(0x1D, CPY, 1) OP(0x1E, XCH, 1) OP(0x1F, SWN, 1)     \
    OP(0x20, GTO, 1) OP(0x21, LTU, 1) OP(0x22, LPM, 1) OP(0x23, EQU, 1)     \
    OP(0x24, REA, 1) OP(0x25, WRI, 1) OP(0x26, PCL, 1) OP(0x27, PCH, 1)     \
    OP(0x28, ROL, 1) OP(0x29, ROR, 1) OP(0x2A, LDX, 2) OP(0x2B, LDY, 2)     \
    OP(0x2C, JZ,  1) OP(0x2D, JNZ, 1) OP(0x2E, SPL, 1) OP(0x2F, PLL, 1)     \
    OP(0x30, PPC, 1) OP(0x31, CLI, 1) OP(0x32, CLO, 1) OP(0x33, SBK, 1)     \
    OP(0x34, GBK, 1) OP(0x35, SPH, 1) OP(0x36, LDR, 2) OP(0x37, RDX, 1)     \
    OP(0x38, SPM, 1) OP(0x39, SPG, 1) OP(0x3A, SER, 1) OP(0x3B, SCM, 1)     \
    OP(0x3C, RTI, 1) OP(0x3D, SYS, 2) OP(0x3E, RTE, 1) OP(0x3F, GSR, 1)     \
    OP(0x40, SSR, 1) OP(0x41, CAL, 1)

#define GP8_NUM_OPCODES 0x42

#endif
