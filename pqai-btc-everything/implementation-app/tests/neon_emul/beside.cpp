/* beside.cpp: the emulated instructions of tests/neon_emul/arm_neon.h beside the real ones, on a machine that has them
 * (Apple silicon, 64-bit ARM with sha2): each of SHA256H, SHA256H2, SHA256SU0 and SHA256SU1 on random operands, both
 * ways, and vaddq_u32 with a load and a store.
 *
 *     g++ -O2 -std=gnu++17 -o beside tests/neon_emul/beside.cpp && ./beside
 *
 * Not with -I tests/neon_emul: the first arm_neon.h read here must be the compiler's. Prints the number of operand
 * sets and of differences for each instruction, and ends with 0 if there is none. tests/armsha_emulated.py runs it
 * where the machine is arm64. Written on a machine without the instructions: until it has run on one, it shows nothing.
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <arm_neon.h>

/* the real ones, as functions on arrays of four words */
static void real_h(uint32_t r[4], const uint32_t a[4], const uint32_t b[4], const uint32_t c[4]) { vst1q_u32(r, vsha256hq_u32(vld1q_u32(a), vld1q_u32(b), vld1q_u32(c))); }
static void real_h2(uint32_t r[4], const uint32_t a[4], const uint32_t b[4], const uint32_t c[4]) { vst1q_u32(r, vsha256h2q_u32(vld1q_u32(a), vld1q_u32(b), vld1q_u32(c))); }
static void real_su0(uint32_t r[4], const uint32_t a[4], const uint32_t b[4]) { vst1q_u32(r, vsha256su0q_u32(vld1q_u32(a), vld1q_u32(b))); }
static void real_su1(uint32_t r[4], const uint32_t a[4], const uint32_t b[4], const uint32_t c[4]) { vst1q_u32(r, vsha256su1q_u32(vld1q_u32(a), vld1q_u32(b), vld1q_u32(c))); }
static void real_add(uint32_t r[4], const uint32_t a[4], const uint32_t b[4]) { vst1q_u32(r, vaddq_u32(vld1q_u32(a), vld1q_u32(b))); }

/* the emulated ones under other names: the compiler's header may have any of these as a macro or as a function */
#undef vld1q_u32
#undef vst1q_u32
#undef vaddq_u32
#undef vsha256hq_u32
#undef vsha256h2q_u32
#undef vsha256su0q_u32
#undef vsha256su1q_u32
#define uint32x4_t emul_uint32x4_t
#define vld1q_u32 emul_vld1q_u32
#define vst1q_u32 emul_vst1q_u32
#define vaddq_u32 emul_vaddq_u32
#define vsha256hq_u32 emul_vsha256hq_u32
#define vsha256h2q_u32 emul_vsha256h2q_u32
#define vsha256su0q_u32 emul_vsha256su0q_u32
#define vsha256su1q_u32 emul_vsha256su1q_u32
#define QSB_NEON_EMUL_ON_ARM 1
#include "arm_neon.h"

static void emul_h(uint32_t r[4], const uint32_t a[4], const uint32_t b[4], const uint32_t c[4]) { vst1q_u32(r, vsha256hq_u32(vld1q_u32(a), vld1q_u32(b), vld1q_u32(c))); }
static void emul_h2(uint32_t r[4], const uint32_t a[4], const uint32_t b[4], const uint32_t c[4]) { vst1q_u32(r, vsha256h2q_u32(vld1q_u32(a), vld1q_u32(b), vld1q_u32(c))); }
static void emul_su0(uint32_t r[4], const uint32_t a[4], const uint32_t b[4]) { vst1q_u32(r, vsha256su0q_u32(vld1q_u32(a), vld1q_u32(b))); }
static void emul_su1(uint32_t r[4], const uint32_t a[4], const uint32_t b[4], const uint32_t c[4]) { vst1q_u32(r, vsha256su1q_u32(vld1q_u32(a), vld1q_u32(b), vld1q_u32(c))); }
static void emul_add(uint32_t r[4], const uint32_t a[4], const uint32_t b[4]) { vst1q_u32(r, vaddq_u32(vld1q_u32(a), vld1q_u32(b))); }

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint32_t rng(void) {                      /* xorshift64 */
    rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7; rng_state ^= rng_state << 17;
    return (uint32_t)(rng_state >> 16);
}

int main() {
    const long n = 4000000;
    long bad[5] = {0, 0, 0, 0, 0};
    for (long t = 0; t < n; t++) {
        uint32_t a[4], b[4], c[4], x[4], y[4];
        for (int i = 0; i < 4; i++) {
            a[i] = rng(); b[i] = rng(); c[i] = rng();
            if (t % 8 == 1) a[i] = t % 16 == 1 ? 0 : 0xffffffffu;       /* some sets with words all zeros or all ones */
            if (t % 8 == 2) b[i] = t % 16 == 2 ? 0 : 0xffffffffu;
            if (t % 8 == 3) c[i] = t % 16 == 3 ? 0 : 0xffffffffu;
        }
        real_h(x, a, b, c); emul_h(y, a, b, c); bad[0] += memcmp(x, y, 16) != 0;
        real_h2(x, a, b, c); emul_h2(y, a, b, c); bad[1] += memcmp(x, y, 16) != 0;
        real_su0(x, a, b); emul_su0(y, a, b); bad[2] += memcmp(x, y, 16) != 0;
        real_su1(x, a, b, c); emul_su1(y, a, b, c); bad[3] += memcmp(x, y, 16) != 0;
        real_add(x, a, b); emul_add(y, a, b); bad[4] += memcmp(x, y, 16) != 0;
    }
    printf("sets %ld sha256h %ld sha256h2 %ld sha256su0 %ld sha256su1 %ld add %ld\n", n, bad[0], bad[1], bad[2], bad[3], bad[4]);
    return (bad[0] | bad[1] | bad[2] | bad[3] | bad[4]) != 0;
}
