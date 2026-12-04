CC ?= cc
CFLAGS ?= -std=c99 -O2 -Wall -Wextra -pedantic

SRC = cpu.c bus.c display.c media.c main.c
HDR = gp8.h bus.h devices.h opcodes.h

gp8: $(SRC) $(HDR)
	$(CC) $(CFLAGS) -o $@ $(SRC)

clean:
	rm -f gp8 gp8.exe

.PHONY: clean
