CC ?= cc
CFLAGS ?= -std=c99 -O2 -Wall -Wextra -pedantic

# Windows tools carry .exe; the clean command and paths differ there too.
EXE :=
RM = rm -f
TMP_CLEAN = rm -f tests/tmp/*
ifdef OS
ifeq ($(OS),Windows_NT)
EXE := .exe
RM = del /Q
TMP_CLEAN = del /Q tests\tmp\* 2>NUL
endif
endif

SIM_BIN = sim/gp8$(EXE)
ASM_BIN = asm/gp8asm$(EXE)
DIS_BIN = asm/gp8dis$(EXE)
TEST_BIN = tests/run_tests$(EXE)

ifeq ($(OS),Windows_NT)
CLEAN_FILES = sim\gp8.exe asm\gp8asm.exe asm\gp8dis.exe tests\run_tests.exe
else
CLEAN_FILES = $(SIM_BIN) $(ASM_BIN) $(DIS_BIN) $(TEST_BIN)
endif

SIM_SRC = sim/cpu.c sim/bus.c sim/display.c sim/media.c sim/main.c
SIM_HDR = sim/gp8.h sim/bus.h sim/devices.h sim/opcodes.h
ASM_LIB = asm/asm.c asm/expr.c asm/util.c asm/lexer.c asm/symbols.c \
          asm/files.c asm/statement.c asm/process.c asm/macros.c \
          asm/directives.c asm/alloc.c asm/output.c
ASM_SRC = asm/gp8asm.c $(ASM_LIB)
ASM_HDR = asm/asm.h asm/asm_internal.h asm/util.h sim/opcodes.h

# gp8asm finds lib/prelude.inc at ../lib from its own directory.
all: $(SIM_BIN) $(ASM_BIN) $(DIS_BIN)

$(SIM_BIN): $(SIM_SRC) $(SIM_HDR)
	$(CC) $(CFLAGS) -o $@ $(SIM_SRC)

$(ASM_BIN): $(ASM_SRC) $(ASM_HDR)
	$(CC) -Isim $(CFLAGS) -o $@ $(ASM_SRC)

$(DIS_BIN): asm/gp8dis.c sim/opcodes.h
	$(CC) -Isim $(CFLAGS) -o $@ asm/gp8dis.c

# The test runner drives the tools as separate processes, so it links only
# against the C library. Run from the repository root; it finds tests/golden,
# tests/sim and tests/tmp relative to the working directory.
$(TEST_BIN): tests/run_tests.c
	$(CC) $(CFLAGS) -o $@ tests/run_tests.c

test: all $(TEST_BIN)
	$(TEST_BIN)

clean:
	-$(RM) $(CLEAN_FILES)
	-$(TMP_CLEAN)

.PHONY: all test clean
