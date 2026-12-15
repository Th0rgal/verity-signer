#include <stdint.h>
#include <stddef.h>
#include <string.h>

typedef int (*uc_mem_fn)(void *, uint64_t, void *, size_t);
typedef int (*uc_mem_wfn)(void *, uint64_t, const void *, size_t);

typedef struct {
    void *uch;
    uc_mem_fn mem_read;
    uc_mem_wfn mem_write;
    uint64_t insn_count;
    uint64_t msg_words_written;
    uint64_t hout_words_read;
    uint64_t csr_writes;
    uint64_t csr_reads;
    uint64_t starts;
    uint64_t inject_after_starts;
    uint32_t flags;
    uint32_t clobber_msg33;
    uint32_t inject_error;
    uint32_t retain_msg;
    uint32_t count_insns;
    uint32_t msg[50];
    uint32_t hout[50];
} SceSim;

static inline uint64_t rotl64(uint64_t x, unsigned n)
{
    return n ? ((x << n) | (x >> (64 - n))) : x;
}

static void keccak_f1600(uint64_t s[25])
{
    static const uint64_t rc[24] = {
        0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
        0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
        0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
        0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
        0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
        0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL,
    };
    static const unsigned rho[24] = {
        1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
    };
    static const unsigned pi[24] = {
        10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
    };
    for (unsigned r = 0; r < 24; ++r) {
        uint64_t c[5], d[5], t;
        for (unsigned x = 0; x < 5; ++x)
            c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
        for (unsigned x = 0; x < 5; ++x) {
            d[x] = c[(x + 4) % 5] ^ rotl64(c[(x + 1) % 5], 1);
            for (unsigned y = 0; y < 25; y += 5)
                s[y + x] ^= d[x];
        }
        t = s[1];
        for (unsigned i = 0; i < 24; ++i) {
            unsigned j = pi[i];
            uint64_t tmp = s[j];
            s[j] = rotl64(t, rho[i]);
            t = tmp;
        }
        for (unsigned y = 0; y < 25; y += 5) {
            uint64_t b0 = s[y], b1 = s[y + 1], b2 = s[y + 2], b3 = s[y + 3], b4 = s[y + 4];
            s[y + 0] = b0 ^ ((~b1) & b2);
            s[y + 1] = b1 ^ ((~b2) & b3);
            s[y + 2] = b2 ^ ((~b3) & b4);
            s[y + 3] = b3 ^ ((~b4) & b0);
            s[y + 4] = b4 ^ ((~b0) & b1);
        }
        s[0] ^= rc[r];
    }
}

void on_code(void *uc, uint64_t address, uint32_t size, void *user)
{
    (void)uc; (void)address; (void)size;
    SceSim *sim = (SceSim *)user;
    if (sim->count_insns)
        sim->insn_count++;
}

void on_msg_write(void *uc, int type, uint64_t addr, int size, int64_t value, void *user)
{
    (void)uc; (void)type; (void)size;
    SceSim *sim = (SceSim *)user;
    unsigned idx = (unsigned)((addr - 0x40020400ULL) >> 2);
    if (idx < 50u) {
        sim->msg[idx] = (uint32_t)value;
        sim->msg_words_written++;
    }
}

void on_hout_read(void *uc, int type, uint64_t addr, int size, int64_t value, void *user)
{
    (void)type; (void)addr; (void)size; (void)value;
    SceSim *sim = (SceSim *)user;
    sim->hout_words_read++;
    if (sim->inject_error == 2u && sim->starts >= sim->inject_after_starts) {
        uint32_t err = 1u;
        sim->mem_write(uc, 0x40028060ULL, &err, 4);
    }
}

void on_hash_write(void *uc, int type, uint64_t addr, int size, int64_t value, void *user)
{
    (void)type; (void)size;
    SceSim *sim = (SceSim *)user;
    sim->csr_writes++;
    uint32_t val = (uint32_t)value;
    if (addr == 0x4002b00cULL) {
        sim->flags &= ~val;
    } else if (addr == 0x4002b004ULL && val == 0x5au) {
        uint64_t lanes[25];
        sim->starts++;
        for (unsigned i = 0; i < 25u; ++i)
            lanes[i] = ((uint64_t)sim->msg[2u * i] << 32) | (uint64_t)sim->msg[2u * i + 1u];
        keccak_f1600(lanes);
        for (unsigned i = 0; i < 25u; ++i) {
            sim->hout[2u * i] = (uint32_t)(lanes[i] >> 32);
            sim->hout[2u * i + 1u] = (uint32_t)lanes[i];
        }
        sim->mem_write(uc, 0x40020600ULL, sim->hout, 200);
        if (sim->clobber_msg33) {
            sim->msg[33u ^ 1u] ^= 1u;
            sim->mem_write(uc, 0x40020400ULL + 4ULL * (33u ^ 1u), &sim->msg[33u ^ 1u], 4);
        }
        if (!sim->retain_msg) {
            memset(sim->msg, 0, sizeof sim->msg);
            sim->mem_write(uc, 0x40020400ULL, sim->msg, 200);
        }
        if (sim->inject_error == 1u && sim->starts >= sim->inject_after_starts) {
            uint32_t err = 1u;
            sim->mem_write(uc, 0x40028018ULL, &err, 4);
        }
        sim->flags = 1u;
        sim->mem_write(uc, 0x4002b00cULL, &sim->flags, 4);
    }
}

void on_csr_read(void *uc, int type, uint64_t addr, int size, int64_t value, void *user)
{
    (void)type; (void)size; (void)value;
    SceSim *sim = (SceSim *)user;
    if (addr == 0x4002b00cULL)
        sim->mem_write(uc, 0x4002b00cULL, &sim->flags, 4);
    if ((addr >= 0x4002b000ULL && addr <= 0x4002b03fULL) ||
        (addr >= 0x40028000ULL && addr <= 0x4002807fULL) ||
        addr == 0x40040064ULL) {
        sim->csr_reads++;
    }
}
