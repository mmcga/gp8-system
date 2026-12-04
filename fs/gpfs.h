/* gpfs.h - the GP8K flash file system (GPFS), host side.
 *
 * The same on-flash format as kernel/fs.asm (spec/kernel.md §6), used to
 * build formatted flash images, to put files into them, and to read what
 * the GP-8 wrote.
 *
 * Layout (flash pages 1-6, sectors of 4KiB, sector s at s * 0x1000):
 *   sectors 16, 17   the file table; one is active, the other is the GP-8's
 *                    compaction target. Slot 0: "GPFS", generation. Slots
 *                    1-127, 32 bytes each: state (0xFF free, 0x55 live,
 *                    0x00 dead), id, parent id, type (1 file, 2 directory),
 *                    first data sector (0xFF: empty), 3 reserved, name[12]
 *                    (NUL padded), 12 reserved. The root is id 0 and has no
 *                    entry.
 *   sectors 18-111   data: +0 0x55 (allocated), +1 next sector (0xFF: last),
 *                    +2/+3 byte count (little-endian; 0xFFFF: unfinalized),
 *                    +4..+515 the 0xFF markers: bit i (byte 4 + i / 8, bit
 *                    i % 8) is cleared when data byte i is 0xFF, so the
 *                    length of an unfinalized sector can be recovered,
 *                    +516..+4095 data (3580 bytes).
 *
 * Writing only ever clears bits, as programming NOR flash does, so a file
 * system built here is in the state the GP-8 itself would leave it in.
 */
#ifndef GP8_GPFS_H
#define GP8_GPFS_H

#include <stdbool.h>
#include <stdio.h>
#include <stddef.h>
#include <stdint.h>

#define GPFS_FLASH_SIZE 0x80000
#define GPFS_SECTOR     0x1000
#define GPFS_TAB0       16          /* first of the two table sectors */
#define GPFS_SEC_FIRST  18          /* first data sector */
#define GPFS_SEC_END    112         /* one past the last data sector */
#define GPFS_DATA_OFF   0x204       /* data offset within a sector */
#define GPFS_DATA       (GPFS_SECTOR - GPFS_DATA_OFF)
#define GPFS_CS_A       0x1C4       /* the sector's checksum (spec/kernel.md */
#define GPFS_CS_B       0x1C5       /* section 6.2) ... */
#define GPFS_CS_SEAL    0x1C6       /* ... and 0x55 here once it is written */
#define GPFS_SEALED     0x55
#define GPFS_SLOTS      128         /* slot 0 is the table header */
#define GPFS_NAMELEN    12

enum { GPFS_DEAD = 0x00, GPFS_LIVE = 0x55, GPFS_FREE = 0xFF };
enum { GPFS_T_FILE = 1, GPFS_T_DIR = 2 };

typedef struct {
    int slot;                       /* 0 for the root */
    int id, parent, type, first;
    char name[GPFS_NAMELEN + 1];
} GpfsEntry;

typedef struct {
    uint8_t *f;                     /* the whole 512KiB flash */
    int tab;                        /* the active table: 0 or 1 */
    char err[200];                  /* the last error */
} Gpfs;

/* Erase sectors 16-111 and write an empty file system. */
void gpfs_format(uint8_t *flash);
/* Find the active table; false if there is no file system. */
bool gpfs_mount(Gpfs *fs, uint8_t *flash);

/* Look a path up from the root ("." and ".." work); false if not found. */
bool gpfs_lookup(Gpfs *fs, const char *path, GpfsEntry *out);
/* The live entries of directory id, in table order; returns the count. */
int gpfs_children(Gpfs *fs, int id, GpfsEntry *out);
/* The bytes in a file's sectors. */
long gpfs_size(Gpfs *fs, const GpfsEntry *e);
/* A file's contents, malloc'd (*len bytes); NULL if e is not a file. */
uint8_t *gpfs_read(Gpfs *fs, const GpfsEntry *e, size_t *len);
/* The data sectors not allocated. */
int gpfs_free_sectors(Gpfs *fs);

/* Writing. Each returns false with fs->err set on failure. */
bool gpfs_mkdir(Gpfs *fs, const char *path);       /* an existing one is fine */
bool gpfs_makedirs(Gpfs *fs, const char *path);
bool gpfs_write(Gpfs *fs, const char *path, const uint8_t *data, size_t len);

/* Sector s's checksum: 1 if it matches, 0 if not, -1 if it is not sealed. */
int gpfs_sector_ok(Gpfs *fs, int s);

/* Check the whole file system, as the kernel would find it (spec/kernel.md
 * 6.2, 6.3), writing what it finds to out. Returns the number of problems
 * that are damage: a chain that breaks, loops or runs into another file's
 * sector, a lost entry, a checksum that does not match. What a RESET leaves
 * (an unreachable sector, a last sector without its count) is reported but
 * not counted: the kernel repairs it on the next write. */
int gpfs_check(Gpfs *fs, FILE *out);

#endif
