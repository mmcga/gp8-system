CC ?= cc
CFLAGS ?= -std=c99 -O2 -Wall -Wextra -pedantic

# Every program is built into bin/. Windows programs carry .exe. Without a
# Unix shell on the PATH, make on Windows runs recipes with cmd.exe (and
# SHELL stays the bare default "sh.exe"), so clean and copy use cmd commands.
EXE :=
ifeq ($(OS),Windows_NT)
EXE := .exe
endif
RM_BIN = rm -rf bin
TMP_CLEAN = rm -f tests/tmp/*
COPY_LEAN = cp lean/.lake/build/bin/gp8lean$(EXE) bin/gp8lean$(EXE)
ifeq ($(OS),Windows_NT)
ifeq ($(findstring /,$(SHELL)),)
RM_BIN = rmdir /S /Q bin 2>NUL
TMP_CLEAN = del /Q tests\tmp\* 2>NUL
COPY_LEAN = copy /Y lean\.lake\build\bin\gp8lean.exe bin\gp8lean.exe >NUL
endif
endif

SIM_BIN = bin/gp8$(EXE)
ASM_BIN = bin/gp8asm$(EXE)
DIS_BIN = bin/gp8dis$(EXE)
FS_BIN = bin/gp8fs$(EXE)
TEST_BIN = bin/run_tests$(EXE)
KERNEL_BIN = bin/kernel.bin
KERNEL_LST = bin/kernel.lst
SYSTEM_IMG = bin/gp8.img

# A command that runs the assembler from a recipe. cmd.exe will split an
# unqualified forward-slash path, so the Windows form starts with ".\".
ASM_RUN = $(ASM_BIN)
FS_RUN = $(FS_BIN)
ifeq ($(OS),Windows_NT)
ifeq ($(findstring /,$(SHELL)),)
ASM_RUN = .\bin\gp8asm.exe
FS_RUN = .\bin\gp8fs.exe
endif
endif

SIM_SRC = sim/cpu.c sim/bus.c sim/display.c sim/media.c sim/main.c
SIM_HDR = sim/gp8.h sim/bus.h sim/devices.h sim/opcodes.h
ASM_LIB = asm/asm.c asm/expr.c asm/util.c asm/lexer.c asm/symbols.c \
          asm/files.c asm/statement.c asm/process.c asm/macros.c \
          asm/directives.c asm/alloc.c asm/output.c
ASM_SRC = asm/gp8asm.c $(ASM_LIB)
ASM_HDR = asm/asm.h asm/asm_internal.h asm/util.h sim/opcodes.h
FS_SRC = fs/gp8fs.c fs/gpfs.c $(ASM_LIB)
FS_HDR = fs/gpfs.h $(ASM_HDR)

# The GP8K kernel and resident OS (kernel/); see docs/kernel.md.
KERNEL_SRC = $(wildcard kernel/*.asm) $(wildcard kernel/*.inc) lib/media.inc lib/prelude.inc

# gp8asm and gp8fs find lib/prelude.inc at ../lib from their directory.
all: $(SIM_BIN) $(ASM_BIN) $(DIS_BIN) $(FS_BIN)

bin:
	mkdir bin

$(SIM_BIN): $(SIM_SRC) $(SIM_HDR) | bin
	$(CC) $(CFLAGS) -o $@ $(SIM_SRC)

$(ASM_BIN): $(ASM_SRC) $(ASM_HDR) | bin
	$(CC) -Isim $(CFLAGS) -o $@ $(ASM_SRC)

$(DIS_BIN): asm/gp8dis.c sim/opcodes.h | bin
	$(CC) -Isim $(CFLAGS) -o $@ asm/gp8dis.c

# The image builder links the assembler to assemble .asm files itself.
$(FS_BIN): $(FS_SRC) $(FS_HDR) | bin
	$(CC) -Isim -Iasm $(CFLAGS) -o $@ $(FS_SRC)

# Assemble the kernel top-level file; its .include files are dependencies.
$(KERNEL_BIN): $(KERNEL_SRC) $(ASM_BIN) | bin
	$(ASM_RUN) kernel/kernel.asm -o $@ -l $(KERNEL_LST)

kernel: $(KERNEL_BIN)

# A flash image to boot: the kernel, and the system's programs (progs/) in
# /bin of an otherwise empty disk.
$(SYSTEM_IMG): $(KERNEL_BIN) $(FS_BIN) $(wildcard progs/*) lib/prelude.inc
	$(FS_RUN) image -o $@ --system

image: $(SYSTEM_IMG)

# The test runner drives the tools as separate processes, so it links only
# against the C library. Run from the repository root; it finds the tools in
# bin/ and tests/golden, tests/sim and tests/tmp relative to the working
# directory.
$(TEST_BIN): tests/run_tests.c sim/opcodes.h | bin
	$(CC) -Isim $(CFLAGS) -o $@ tests/run_tests.c

test: all $(TEST_BIN) $(KERNEL_BIN)
	$(TEST_BIN)

# The Lean model and its proofs (needs Lean 4 with lake; see lean/).
lean: | bin
	cd lean && lake build
	$(COPY_LEAN)

clean:
	-$(RM_BIN)
	-$(TMP_CLEAN)

.PHONY: all test kernel image lean clean
