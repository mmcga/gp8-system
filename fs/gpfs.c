/* gpfs.c - the GP8K flash file system, host side (see gpfs.h). */
#include "gpfs.h"

#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_ENTRIES (GPFS_SLOTS - 1)

static bool fail(Gpfs *fs, const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(fs->err, sizeof fs->err, fmt, ap);
    va_end(ap);
    return false;
}

/* Programming NOR flash can only clear bits. */
static void prog(Gpfs *fs, long addr, uint8_t value)
{
    fs->f[addr] &= value;
}

static long sector_addr(int s)
{
    return (long)s * GPFS_SECTOR;
}

static long entry_addr(Gpfs *fs, int slot)
{
    return sector_addr(GPFS_TAB0 + fs->tab) + slot * 32L;
}

/* A sector number that lies inside the flash (corrupt links may not). */
static bool in_flash(int s)
{
    return s >= 0 && sector_addr(s) < GPFS_FLASH_SIZE;
}

/* ---- the table ---------------------------------------------------------- */

void gpfs_format(uint8_t *flash)
{
    memset(flash + sector_addr(GPFS_TAB0), 0xFF,
           (size_t)(GPFS_SEC_END - GPFS_TAB0) * GPFS_SECTOR);
    memcpy(flash + sector_addr(GPFS_TAB0), "GPFS\0", 5);
}

bool gpfs_mount(Gpfs *fs, uint8_t *flash)
{
    bool ok[2];
    int gen[2];
    fs->f = flash;
    fs->err[0] = 0;
    for (int t = 0; t < 2; t++) {
        const uint8_t *h = flash + sector_addr(GPFS_TAB0 + t);
        ok[t] = memcmp(h, "GPFS", 4) == 0;
        gen[t] = h[4];
    }
    if (!ok[0] && !ok[1])
        return fail(fs, "no file system");
    if (ok[0] && ok[1])
        fs->tab = gen[1] == ((gen[0] + 1) & 0xFF) ? 1 : 0;
    else
        fs->tab = ok[0] ? 0 : 1;
    return true;
}

static void decode(Gpfs *fs, int slot, GpfsEntry *e)
{
    const uint8_t *p = fs->f + entry_addr(fs, slot);
    e->slot = slot;
    e->id = p[1];
    e->parent = p[2];
    e->type = p[3];
    e->first = p[4];
    memcpy(e->name, p + 8, GPFS_NAMELEN);
    e->name[GPFS_NAMELEN] = 0;          /* the name ends at its first NUL */
}

/* The live entries, in table order. An update (a rename, a truncation)
 * writes the new entry before it kills the old one, so after a RESET in
 * between two live entries have the same id: as the kernel does, the later
 * one counts and the earlier is left out. */
static int entries(Gpfs *fs, GpfsEntry *out)
{
    int n = 0;
    for (int slot = 1; slot < GPFS_SLOTS; slot++)
        if (fs->f[entry_addr(fs, slot)] == GPFS_LIVE) {
            GpfsEntry e;
            decode(fs, slot, &e);
            int k = 0;
            while (k < n && out[k].id != e.id)
                k++;
            out[k] = e;             /* (a later duplicate replaces it) */
            if (k == n)
                n++;
        }
    return n;
}

static void root(GpfsEntry *e)
{
    memset(e, 0, sizeof *e);
    e->type = GPFS_T_DIR;
    e->first = GPFS_FREE;
    strcpy(e->name, "/");
}

/* The entry with this id; when ids repeat (a corrupt table), the last. */
static const GpfsEntry *by_id(const GpfsEntry *ents, int n, int id)
{
    const GpfsEntry *found = NULL;
    for (int i = 0; i < n; i++)
        if (ents[i].id == id)
            found = &ents[i];
    return found;
}

bool gpfs_lookup(Gpfs *fs, const char *path, GpfsEntry *out)
{
    GpfsEntry ents[MAX_ENTRIES], node;
    int n = entries(fs, ents);
    bool have = true;
    root(&node);
    for (const char *p = path; *p;) {
        if (*p == '/') {
            p++;
            continue;
        }
        size_t len = strcspn(p, "/");
        if (!have || node.type != GPFS_T_DIR)
            return false;
        if (len == 1 && p[0] == '.') {
            /* stay */
        } else if (len == 2 && p[0] == '.' && p[1] == '.') {
            if (node.parent == 0 || node.id == 0) {
                root(&node);
            } else {
                const GpfsEntry *up = by_id(ents, n, node.parent);
                if (!up)
                    return false;
                node = *up;
            }
        } else {
            have = false;
            for (int i = 0; i < n; i++)
                if (ents[i].parent == node.id && strlen(ents[i].name) == len &&
                    !memcmp(ents[i].name, p, len)) {
                    node = ents[i];
                    have = true;
                    break;
                }
        }
        p += len;
    }
    if (have && out)
        *out = node;
    return have;
}

int gpfs_children(Gpfs *fs, int id, GpfsEntry *out)
{
    GpfsEntry ents[MAX_ENTRIES];
    int n = entries(fs, ents), k = 0;
    for (int i = 0; i < n; i++)
        if (ents[i].parent == id)
            out[k++] = ents[i];
    return k;
}

/* ---- data --------------------------------------------------------------- */

/* The sectors of a chain, at most GPFS_SEC_END of them. */
static int chain(Gpfs *fs, int first, int *out)
{
    int n = 0;
    for (int s = first; s != GPFS_FREE && n < GPFS_SEC_END && in_flash(s);
         s = fs->f[sector_addr(s) + 1])
        out[n++] = s;
    return n;
}

/* The data bytes in sector s. A sector whose count was not written, or
 * only its low byte (a RESET in between), has 0xFF as the count's high
 * byte; it is measured as the kernel measures it: up to its last byte that
 * is not 0xFF, or its last cleared 0xFF marker, whichever is later. */
static int count(Gpfs *fs, int s)
{
    const uint8_t *b = fs->f + sector_addr(s);
    int n = b[2] | b[3] << 8;
    if (b[3] != 0xFF)
        return n < GPFS_DATA ? n : GPFS_DATA;
    n = 0;
    for (int i = GPFS_DATA - 1; i >= 0; i--)
        if (b[GPFS_DATA_OFF + i] != 0xFF) {
            n = i + 1;
            break;
        }
    for (int i = GPFS_DATA - 1; i >= 0; i--)
        if (!(b[4 + i / 8] & (1 << (i % 8)))) {
            if (i + 1 > n)
                n = i + 1;
            break;
        }
    return n;
}

/* The checksum of sector s, as the kernel computes it: a = the count's low
 * byte, b = its high byte, then for each data byte d, a += d and b += a,
 * modulo 256. */
static void checksum(Gpfs *fs, int s, uint8_t *a, uint8_t *b)
{
    const uint8_t *p = fs->f + sector_addr(s);
    int n = p[2] | p[3] << 8;
    *a = p[2];
    *b = p[3];
    for (int i = 0; i < n && i < GPFS_DATA; i++) {
        *a = (uint8_t)(*a + p[GPFS_DATA_OFF + i]);
        *b = (uint8_t)(*b + *a);
    }
}

int gpfs_sector_ok(Gpfs *fs, int s)
{
    const uint8_t *p = fs->f + sector_addr(s);
    uint8_t a, b;
    if (p[GPFS_CS_SEAL] != GPFS_SEALED)
        return -1;
    checksum(fs, s, &a, &b);
    return p[GPFS_CS_A] == a && p[GPFS_CS_B] == b;
}

/* Write sector s's checksum and seal; its count is written. */
static void seal(Gpfs *fs, int s)
{
    uint8_t a, b;
    checksum(fs, s, &a, &b);
    prog(fs, sector_addr(s) + GPFS_CS_A, a);
    prog(fs, sector_addr(s) + GPFS_CS_B, b);
    prog(fs, sector_addr(s) + GPFS_CS_SEAL, GPFS_SEALED);
}

long gpfs_size(Gpfs *fs, const GpfsEntry *e)
{
    int secs[GPFS_SEC_END];
    long total = 0;
    if (e->type != GPFS_T_FILE)
        return 0;
    for (int i = 0, n = chain(fs, e->first, secs); i < n; i++)
        total += count(fs, secs[i]);
    return total;
}

uint8_t *gpfs_read(Gpfs *fs, const GpfsEntry *e, size_t *len)
{
    int secs[GPFS_SEC_END];
    if (e->type != GPFS_T_FILE)
        return NULL;
    uint8_t *data = malloc((size_t)gpfs_size(fs, e) + 1);
    size_t at = 0;
    if (!data)
        return NULL;
    for (int i = 0, n = chain(fs, e->first, secs); i < n; i++) {
        int c = count(fs, secs[i]);
        memcpy(data + at, fs->f + sector_addr(secs[i]) + GPFS_DATA_OFF, (size_t)c);
        at += (size_t)c;
    }
    *len = at;
    return data;
}

int gpfs_free_sectors(Gpfs *fs)
{
    int n = 0;
    for (int s = GPFS_SEC_FIRST; s < GPFS_SEC_END; s++)
        n += fs->f[sector_addr(s)] == GPFS_FREE;
    return n;
}

/* ---- checking ----------------------------------------------------------- */

/* The path of entry e, or its name and "(lost)" when no path reaches it. */
static void path_of(const GpfsEntry *ents, int n, const GpfsEntry *e, char *out, size_t size)
{
    char tmp[256];
    const GpfsEntry *node = e;
    int depth = 0;
    out[0] = 0;
    while (node && depth++ < GPFS_SLOTS) {
        snprintf(tmp, sizeof tmp, "/%s%s", node->name, out);
        snprintf(out, size, "%s", tmp);
        if (node->parent == 0)
            return;
        node = by_id(ents, n, node->parent);
    }
    snprintf(tmp, sizeof tmp, "%s (lost)", e->name);
    snprintf(out, size, "%s", tmp);
}

int gpfs_check(Gpfs *fs, FILE *out)
{
    GpfsEntry ents[MAX_ENTRIES];
    int n = entries(fs, ents), damage = 0, owner[GPFS_SEC_END];
    int files = 0, dirs = 0, used = 0, unsealed = 0;
    char path[256], other[256];
    for (int s = 0; s < GPFS_SEC_END; s++)
        owner[s] = -1;
    for (int i = 0; i < n; i++) {
        const GpfsEntry *e = &ents[i];
        path_of(ents, n, e, path, sizeof path);
        if (e->parent != 0) {
            const GpfsEntry *p = by_id(ents, n, e->parent);
            if (!p || p->type != GPFS_T_DIR) {
                fprintf(out, "lost: %s: directory %d does not exist\n", path, e->parent);
                damage++;
            }
        }
        if (e->type == GPFS_T_DIR) {
            dirs++;
            continue;
        }
        files++;
        for (int s = e->first, len = 0; s != GPFS_FREE; len++) {
            if (s < GPFS_SEC_FIRST || s >= GPFS_SEC_END) {
                fprintf(out, "damaged: %s: links to sector %d, outside the data\n", path, s);
                damage++;
                break;
            }
            const uint8_t *b = fs->f + sector_addr(s);
            if (b[0] != GPFS_LIVE) {
                fprintf(out, "damaged: %s: links to sector %d, which is free\n", path, s);
                damage++;
                break;
            }
            if (owner[s] == i) {
                fprintf(out, "damaged: %s: its chain loops at sector %d\n", path, s);
                damage++;
                break;
            }
            if (owner[s] >= 0) {
                path_of(ents, n, &ents[owner[s]], other, sizeof other);
                fprintf(out, "damaged: %s: sector %d belongs to %s too\n", path, s, other);
                damage++;
                break;
            }
            owner[s] = i;
            used++;
            int ok = gpfs_sector_ok(fs, s);
            if (ok == 0) {
                fprintf(out, "damaged: %s: sector %d fails its checksum\n", path, s);
                damage++;
            } else if (ok < 0) {
                if (b[3] == 0xFF && b[1] == GPFS_FREE)
                    fprintf(out, "unfinished: %s: last sector %d has no count "
                            "(repaired on the next write)\n", path, s);
                else
                    unsealed++;
            }
            s = b[1];
        }
    }
    for (int s = GPFS_SEC_FIRST; s < GPFS_SEC_END; s++)
        if (fs->f[sector_addr(s)] == GPFS_LIVE && owner[s] < 0)
            fprintf(out, "unreachable: sector %d belongs to no file "
                    "(erased on the next write, unless there is damage)\n", s);
    if (unsealed)
        fprintf(out, "%d sector%s without a checksum\n", unsealed, unsealed == 1 ? "" : "s");
    fprintf(out, "%d file%s, %d director%s, %d sector%s in use: %s\n",
            files, files == 1 ? "" : "s", dirs, dirs == 1 ? "y" : "ies",
            used, used == 1 ? "" : "s", damage ? "damaged" : "no damage");
    return damage;
}

/* ---- writing ------------------------------------------------------------ */

static int free_slot(Gpfs *fs)
{
    for (int slot = 1; slot < GPFS_SLOTS; slot++) {
        const uint8_t *p = fs->f + entry_addr(fs, slot);
        int k = 0;
        while (k < 32 && p[k] == 0xFF)
            k++;
        if (k == 32)
            return slot;
    }
    return -1;
}

static int new_id(Gpfs *fs)
{
    GpfsEntry ents[MAX_ENTRIES];
    int n = entries(fs, ents);
    for (int id = 1; id < 255; id++) {
        int i = 0;
        while (i < n && ents[i].id != id)
            i++;
        if (i == n)
            return id;
    }
    return -1;
}

static int alloc_sector(Gpfs *fs)
{
    for (int s = GPFS_SEC_FIRST; s < GPFS_SEC_END; s++)
        if (fs->f[sector_addr(s)] == GPFS_FREE) {
            prog(fs, sector_addr(s), GPFS_LIVE);
            return s;
        }
    return -1;
}

/* Add an entry to directory parent. */
static bool add(Gpfs *fs, int parent, const char *name, int type, int first)
{
    size_t len = strlen(name);
    bool bad = len < 1 || len > GPFS_NAMELEN || strchr(name, '/');
    for (size_t i = 0; i < len; i++)        /* as the kernel: '!' to '~' */
        bad |= (uint8_t)name[i] < 0x21 || (uint8_t)name[i] > 0x7E;
    if (bad)
        return fail(fs, "bad name %s", name);
    int slot = free_slot(fs);
    if (slot < 0)
        return fail(fs, "file table full (compaction is done by the GP-8)");
    int eid = new_id(fs);
    if (eid < 0)
        return fail(fs, "out of ids");
    long a = entry_addr(fs, slot);
    uint8_t head[8] = {0xFF, (uint8_t)eid, (uint8_t)parent, (uint8_t)type,
                       (uint8_t)first, 0xFF, 0xFF, 0xFF};
    for (int i = 0; i < 8; i++)
        prog(fs, a + i, head[i]);
    for (int i = 0; i < GPFS_NAMELEN; i++)
        prog(fs, a + 8 + i, (size_t)i < len ? (uint8_t)name[i] : 0);
    prog(fs, a, GPFS_LIVE);
    return true;
}

#define PATH_MAX_LEN 1024

/* The directory a new entry at path goes in, and the entry's name (empty
 * when the path names the root; add() checks it). */
static bool parent_of(Gpfs *fs, const char *path, int *parent, char *name)
{
    const char *start = path, *end = path + strlen(path);
    while (*start == '/')
        start++;
    while (end > start && end[-1] == '/')
        end--;
    if (end - start >= PATH_MAX_LEN)
        return fail(fs, "path too long: %s", path);
    const char *slash = end;
    while (slash > start && slash[-1] != '/')
        slash--;
    /* The directory is "/" + path[start, slash - 1); the name [slash, end). */
    char head[PATH_MAX_LEN + 1];
    size_t hl = slash > start ? (size_t)(slash - 1 - start) : 0;
    head[0] = '/';
    memcpy(head + 1, start, hl);
    head[hl + 1] = 0;
    GpfsEntry d;
    if (!gpfs_lookup(fs, head, &d) || d.type != GPFS_T_DIR)
        return fail(fs, "no such directory: %s", head);
    memcpy(name, slash, (size_t)(end - slash));
    name[end - slash] = 0;
    *parent = d.id;
    return true;
}

bool gpfs_mkdir(Gpfs *fs, const char *path)
{
    GpfsEntry e;
    int parent;
    char name[PATH_MAX_LEN];
    if (gpfs_lookup(fs, path, &e)) {
        if (e.type == GPFS_T_DIR)
            return true;
        return fail(fs, "exists: %s", path);
    }
    return parent_of(fs, path, &parent, name) &&
           add(fs, parent, name, GPFS_T_DIR, GPFS_FREE);
}

bool gpfs_makedirs(Gpfs *fs, const char *path)
{
    char cur[1024];
    size_t n = 0;
    for (const char *p = path; *p;) {
        if (*p == '/') {
            p++;
            continue;
        }
        size_t len = strcspn(p, "/");
        if (n + 1 + len + 1 > sizeof cur)
            return fail(fs, "path too long: %s", path);
        cur[n++] = '/';
        memcpy(cur + n, p, len);
        n += len;
        cur[n] = 0;
        if (!gpfs_mkdir(fs, cur))
            return false;
        p += len;
    }
    return true;
}

bool gpfs_write(Gpfs *fs, const char *path, const uint8_t *data, size_t len)
{
    int parent, first = GPFS_FREE, prev = -1;
    char name[PATH_MAX_LEN];
    if (gpfs_lookup(fs, path, NULL))
        return fail(fs, "exists: %s", path);
    if (!parent_of(fs, path, &parent, name))
        return false;
    for (size_t at = 0; at < len; at += GPFS_DATA) {
        size_t n = len - at < GPFS_DATA ? len - at : GPFS_DATA;
        int s = alloc_sector(fs);
        if (s < 0)
            return fail(fs, "flash full");
        long base = sector_addr(s);
        memcpy(fs->f + base + GPFS_DATA_OFF, data + at, n);
        for (size_t k = 0; k < n; k++)
            if (data[at + k] == 0xFF)
                prog(fs, base + 4 + (long)(k / 8), (uint8_t)~(1u << (k % 8)));
        prog(fs, base + 2, (uint8_t)(n & 0xFF));
        prog(fs, base + 3, (uint8_t)(n >> 8));
        seal(fs, s);
        if (prev < 0)
            first = s;
        else
            prog(fs, sector_addr(prev) + 1, (uint8_t)s);
        prev = s;
    }
    return add(fs, parent, name, GPFS_T_FILE, first);
}
