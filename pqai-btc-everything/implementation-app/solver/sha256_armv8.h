/* sha256_armv8.h: the SHA-256 compression of search.cu with the SHA-256 instructions of ARMv8 (FEAT_SHA256),
 * for the CPU build on Apple silicon and other 64-bit ARM cores. Used only when QSB_ARM_SHA is defined:
 *
 *     g++ -O2 -std=gnu++17 -x c++ -DQSB_HOST_BUILD -DQSB_ARM_SHA -pthread -o search_armsha_cpu search.cu
 *
 * Without QSB_ARM_SHA, search.cu keeps its own C code and this file is not read, so the x86 build and the CUDA
 * build are what they were.
 *
 * Both functions compute exactly what the C versions do:
 *   sha256_compress(s, m)                 one compression of the block m (16 big-endian words) into the state s;
 *   sha256_compress_from(out, s, v, skip, m)
 *                                         the C version starts at round `skip` from the working variables v, which the
 *                                         host computed once from s and the first `skip` words of the block. Those words
 *                                         are the same in m, so a whole compression from s gives the same result. The
 *                                         rounds before a multiple of four are done here from v in C, and the rest with
 *                                         the instructions, four rounds at a time;
 *   sha256_compress_kw(s, kw)             a compression from the block's whole schedule with the round constants
 *                                         added, kw[i] = K[i] + W[i] (mode 8's shared blocks): the instructions take
 *                                         K + W as it is.
 *
 * tests/armsha_emulated.py checks all of them against hashlib and the build against Python, on an emulation of the
 * instructions, where there is no ARM core; tests/armsha_asm.py reads the arm64 code a compiler makes of them.
 */
#ifndef QSB_SHA256_ARMV8_H
#define QSB_SHA256_ARMV8_H

#include <arm_neon.h>

#if !defined(__ARM_FEATURE_SHA2) && !defined(__ARM_FEATURE_CRYPTO)
#error "QSB_ARM_SHA needs the SHA-256 instructions: compile for armv8-a+sha2 (on by default for Apple arm64)"
#endif

/* The schedule's next four words, from the four groups before them: W[i..i+3] from W[i-16..i-1]. */
#define QSB_SHA_SCHED(m0, m1, m2, m3) vsha256su1q_u32(vsha256su0q_u32((m0), (m1)), (m2), (m3))

/* Rounds 4q to 4q + 3 on (abcd, efgh) with K + W of those rounds in `wk`. */
#define QSB_SHA_QUAD_KW(abcd, efgh, wk) do {                                \
        uint32x4_t wk_ = (wk), abcd_ = (abcd);                              \
        (abcd) = vsha256hq_u32((abcd), (efgh), wk_);                        \
        (efgh) = vsha256h2q_u32((efgh), abcd_, wk_);                        \
    } while (0)

/* The sixteen quads of a compression, one after another. */
#define QSB_SHA_QUADS(X) X(0) X(1) X(2) X(3) X(4) X(5) X(6) X(7) X(8) X(9) X(10) X(11) X(12) X(13) X(14) X(15)

/* The rounds from quad q0 on (q0 <= 4) on the working variables, with the block's 16 words in w0 .. w3, four groups
 * of four. Quads 0 to 3 take the block's words as they are. From quad 4 on a group is made from the four before it, in
 * place: for quad q, group q % 4 becomes W[4q .. 4q + 3].
 *
 * Written out quad by quad, with the working variables and the four groups in named variables, and always inlined:
 * nothing is left to the compiler's choice to unroll a loop. As a loop of 16 turns over an array of the groups, indexed
 * with q % 4, this was fast only where the compiler unrolled every turn. Where it did not, the groups stayed in memory
 * and each turn loaded and stored them through a computed index: so clang 18 compiled it for arm64 at -O2 and at -O3
 * alike. */
#define QSB_SHA_QUAD(q, w) QSB_SHA_QUAD_KW(abcd, efgh, vaddq_u32((w), vld1q_u32(K256 + 4 * (q))))
#define QSB_SHA_STEP(q, wa, wb, wc, wd) do { (wa) = QSB_SHA_SCHED((wa), (wb), (wc), (wd)); QSB_SHA_QUAD((q), (wa)); } while (0)
static inline __attribute__((always_inline)) void qsb_sha_rounds(uint32x4_t *abcd_io, uint32x4_t *efgh_io, uint32x4_t w0, uint32x4_t w1,
                                                                 uint32x4_t w2, uint32x4_t w3, int q0) {
    uint32x4_t abcd = *abcd_io, efgh = *efgh_io;
    if (q0 <= 0) QSB_SHA_QUAD(0, w0);
    if (q0 <= 1) QSB_SHA_QUAD(1, w1);
    if (q0 <= 2) QSB_SHA_QUAD(2, w2);
    if (q0 <= 3) QSB_SHA_QUAD(3, w3);
    QSB_SHA_STEP(4, w0, w1, w2, w3); QSB_SHA_STEP(5, w1, w2, w3, w0); QSB_SHA_STEP(6, w2, w3, w0, w1); QSB_SHA_STEP(7, w3, w0, w1, w2);
    QSB_SHA_STEP(8, w0, w1, w2, w3); QSB_SHA_STEP(9, w1, w2, w3, w0); QSB_SHA_STEP(10, w2, w3, w0, w1); QSB_SHA_STEP(11, w3, w0, w1, w2);
    QSB_SHA_STEP(12, w0, w1, w2, w3); QSB_SHA_STEP(13, w1, w2, w3, w0); QSB_SHA_STEP(14, w2, w3, w0, w1); QSB_SHA_STEP(15, w3, w0, w1, w2);
    *abcd_io = abcd; *efgh_io = efgh;
}

__device__ void sha256_compress(uint32_t s[8], const uint32_t *m) {
    uint32x4_t abcd = vld1q_u32(s), efgh = vld1q_u32(s + 4);
    uint32x4_t abcd0 = abcd, efgh0 = efgh;
    qsb_sha_rounds(&abcd, &efgh, vld1q_u32(m), vld1q_u32(m + 4), vld1q_u32(m + 8), vld1q_u32(m + 12), 0);
    vst1q_u32(s, vaddq_u32(abcd, abcd0));
    vst1q_u32(s + 4, vaddq_u32(efgh, efgh0));
}

__device__ void sha256_compress_from(uint32_t out[8], const uint32_t s[8], const uint32_t v[8], int skip, const uint32_t *m) {
    /* The rounds from `skip` up to the next multiple of four, in C as search.cu does them. skip is below 16, so
     * these rounds read block words only. */
    uint32_t a = v[0], b = v[1], c = v[2], d = v[3], e = v[4], f = v[5], g = v[6], h = v[7];
    int q0 = (skip + 3) >> 2;
    for (int i = skip; i < 4 * q0; i++) {
        uint32_t t1 = h + (ROR32(e, 6) ^ ROR32(e, 11) ^ ROR32(e, 25)) + ((e & f) ^ (~e & g)) + K256[i] + m[i];
        uint32_t t2 = (ROR32(a, 2) ^ ROR32(a, 13) ^ ROR32(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
        h = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }
    uint32_t w8[8] = {a, b, c, d, e, f, g, h};
    uint32x4_t abcd = vld1q_u32(w8), efgh = vld1q_u32(w8 + 4);
    qsb_sha_rounds(&abcd, &efgh, vld1q_u32(m), vld1q_u32(m + 4), vld1q_u32(m + 8), vld1q_u32(m + 12), q0);
    vst1q_u32(out, vaddq_u32(abcd, vld1q_u32(s)));
    vst1q_u32(out + 4, vaddq_u32(efgh, vld1q_u32(s + 4)));
}

/* The sixteen quads are written out here too, and the four states of sha256_compress_kw_x4 are named variables: as
 * loops, with the states in arrays, clang 18 unrolled them at some levels of optimisation and not at others. */
#define QSB_SHA_KW1(q) QSB_SHA_QUAD_KW(abcd, efgh, vld1q_u32(kw + 4 * (q)));
__device__ void sha256_compress_kw(uint32_t s[8], const uint32_t *kw) {
    uint32x4_t abcd = vld1q_u32(s), efgh = vld1q_u32(s + 4);
    uint32x4_t abcd0 = abcd, efgh0 = efgh;
    QSB_SHA_QUADS(QSB_SHA_KW1)
    vst1q_u32(s, vaddq_u32(abcd, abcd0));
    vst1q_u32(s + 4, vaddq_u32(efgh, efgh0));
}

/* sha256_compress_kw for n blocks in a row on four states at once: s[k] takes kw[0], .., kw[n - 1]. One state alone
 * leaves the instructions' units idle most of the time, since a round waits for the round before it; four states
 * take turns. The mirror of sha256_x86.h's function; run and timed on an Apple M3 (benchmarks/macbook-m3-hybrid.md). */
#define QSB_SHA_KW_X4 1
#define QSB_SHA_KW4(q) do {                                                                 \
        const uint32x4_t wk4_ = vld1q_u32(k + 4 * (q));                                     \
        QSB_SHA_QUAD_KW(abcd_0, efgh_0, wk4_); QSB_SHA_QUAD_KW(abcd_1, efgh_1, wk4_);       \
        QSB_SHA_QUAD_KW(abcd_2, efgh_2, wk4_); QSB_SHA_QUAD_KW(abcd_3, efgh_3, wk4_);       \
    } while (0);
static inline void sha256_compress_kw_x4(uint32_t (*s)[8], const uint32_t (*kw)[64], uint32_t n) {
    uint32x4_t abcd_0 = vld1q_u32(s[0]), efgh_0 = vld1q_u32(s[0] + 4), abcd_1 = vld1q_u32(s[1]), efgh_1 = vld1q_u32(s[1] + 4);
    uint32x4_t abcd_2 = vld1q_u32(s[2]), efgh_2 = vld1q_u32(s[2] + 4), abcd_3 = vld1q_u32(s[3]), efgh_3 = vld1q_u32(s[3] + 4);
    for (uint32_t b = 0; b < n; b++) {
        const uint32_t *k = kw[b];
        const uint32x4_t abcd0_0 = abcd_0, efgh0_0 = efgh_0, abcd0_1 = abcd_1, efgh0_1 = efgh_1;
        const uint32x4_t abcd0_2 = abcd_2, efgh0_2 = efgh_2, abcd0_3 = abcd_3, efgh0_3 = efgh_3;
        QSB_SHA_QUADS(QSB_SHA_KW4)
        abcd_0 = vaddq_u32(abcd_0, abcd0_0); efgh_0 = vaddq_u32(efgh_0, efgh0_0);
        abcd_1 = vaddq_u32(abcd_1, abcd0_1); efgh_1 = vaddq_u32(efgh_1, efgh0_1);
        abcd_2 = vaddq_u32(abcd_2, abcd0_2); efgh_2 = vaddq_u32(efgh_2, efgh0_2);
        abcd_3 = vaddq_u32(abcd_3, abcd0_3); efgh_3 = vaddq_u32(efgh_3, efgh0_3);
    }
    vst1q_u32(s[0], abcd_0); vst1q_u32(s[0] + 4, efgh_0); vst1q_u32(s[1], abcd_1); vst1q_u32(s[1] + 4, efgh_1);
    vst1q_u32(s[2], abcd_2); vst1q_u32(s[2] + 4, efgh_2); vst1q_u32(s[3], abcd_3); vst1q_u32(s[3] + 4, efgh_3);
}

#endif
