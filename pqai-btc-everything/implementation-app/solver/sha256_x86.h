/* sha256_x86.h: the SHA-256 compression of search.cu with the SHA-256 instructions of x86-64 (the SHA extensions,
 * "SHA-NI": Intel since Goldmont and Ice Lake, AMD since Zen), for the CPU build on such a core. Used only when
 * QSB_X86_SHA is defined:
 *
 *     g++ -O2 -std=gnu++17 -x c++ -DQSB_HOST_BUILD -DQSB_X86_SHA -msha -msse4.1 -pthread -o search_shani_cpu search.cu
 *
 * Without QSB_X86_SHA, search.cu keeps its own C code and this file is not read. Python's hashlib uses these
 * instructions where the core has them, so on such a core the CPU build without them is slower than the Python search.
 *
 * The three functions compute exactly what the C versions do:
 *   sha256_compress(s, m)                 one compression of the block m (16 big-endian words) into the state s;
 *   sha256_compress_from(out, s, v, skip, m)
 *                                         from round `skip`, with the working variables v after the rounds before it,
 *                                         which the host computed from s and the block's first `skip` words. The rounds
 *                                         up to a multiple of four are done here in C, and the rest with the
 *                                         instructions, four rounds at a time;
 *   sha256_compress_kw(s, kw)             a compression from the block's whole schedule with the round constants
 *                                         added, kw[i] = K[i] + W[i]: the instructions take K + W as it is.
 * And for cpu_wide.h, sha256_compress_kw_x4: the same on four states at once.
 *
 * The instructions keep the working variables as two vectors, ABEF and CDGH (a in the highest lane).
 */
#ifndef QSB_SHA256_X86_H
#define QSB_SHA256_X86_H

#include <immintrin.h>

#if !defined(__SHA__) || !defined(__SSE4_1__)
#error "QSB_X86_SHA needs the SHA extensions and SSE4.1: compile with -msha -msse4.1"
#endif

/* The schedule's next four words, from the four groups before them: W[i..i+3] from W[i-16..i-1]. */
#define QSB_SHA_SCHED(m0, m1, m2, m3) \
    _mm_sha256msg2_epu32(_mm_add_epi32(_mm_sha256msg1_epu32((m0), (m1)), _mm_alignr_epi8((m3), (m2), 4)), (m3))

/* Rounds 4q to 4q + 3 with K + W of those rounds in `wk`. */
#define QSB_SHA_QUAD_KW(abef, cdgh, wk) do {                                \
        __m128i wk_ = (wk);                                                 \
        (cdgh) = _mm_sha256rnds2_epu32((cdgh), (abef), wk_);                \
        (abef) = _mm_sha256rnds2_epu32((abef), (cdgh), _mm_shuffle_epi32(wk_, 0x0E)); \
    } while (0)

/* (a, b, c, d, e, f, g, h) as ABEF and CDGH. */
static inline void qsb_sha_pack(const uint32_t v[8], __m128i *abef, __m128i *cdgh) {
    __m128i dcba = _mm_loadu_si128((const __m128i *)v), hgfe = _mm_loadu_si128((const __m128i *)(v + 4));
    __m128i cdab = _mm_shuffle_epi32(dcba, 0xB1), efgh = _mm_shuffle_epi32(hgfe, 0x1B);
    *abef = _mm_alignr_epi8(cdab, efgh, 8);
    *cdgh = _mm_blend_epi16(efgh, cdab, 0xF0);
}

/* ABEF and CDGH back as (a, b, c, d, e, f, g, h). */
static inline void qsb_sha_unpack(__m128i abef, __m128i cdgh, uint32_t out[8]) {
    __m128i feba = _mm_shuffle_epi32(abef, 0x1B), dchg = _mm_shuffle_epi32(cdgh, 0xB1);
    _mm_storeu_si128((__m128i *)out, _mm_blend_epi16(feba, dchg, 0xF0));
    _mm_storeu_si128((__m128i *)(out + 4), _mm_alignr_epi8(dchg, feba, 8));
}

/* Rounds 4q to 4q + 3 from the schedule's group w, W[4q..4q+3]. */
#define QSB_SHA_QUAD_W(q, w) \
    QSB_SHA_QUAD_KW(abef, cdgh, _mm_add_epi32((w), _mm_loadu_si128((const __m128i *)(K256 + 4 * (q)))))
/* Quad q from the group wa, which then becomes the group 16 words on. */
#define QSB_SHA_QUAD_NEXT(q, wa, wb, wc, wd) do {                           \
        QSB_SHA_QUAD_W(q, wa);                                              \
        (wa) = QSB_SHA_SCHED((wa), (wb), (wc), (wd));                       \
    } while (0)
/* The same for a quad below 4: its rounds only from quad q0 on, the schedule always. */
#define QSB_SHA_QUAD_FROM(q, wa, wb, wc, wd) do {                           \
        if ((q) >= q0) QSB_SHA_QUAD_W(q, wa);                               \
        (wa) = QSB_SHA_SCHED((wa), (wb), (wc), (wd));                       \
    } while (0)

/* The rounds from quad q0 on, the schedule made from the block's 16 words m. q0 is 4 at most, since skip is below 16:
 * quads 0 to 3 test it and the twelve after them do not. The 16 quads are written out, with the schedule's four
 * groups in w0 to w3. As a loop over the quads with the groups in an array, g++ -O2 kept the loop, the array in
 * memory and the test of q0 in every turn, and only -O3 unrolled it. Always inlined, so that the tests go where q0 is
 * a constant. */
static inline __attribute__((always_inline)) void qsb_sha_rounds(__m128i *abef_, __m128i *cdgh_, const uint32_t *m, int q0) {
    __m128i abef = *abef_, cdgh = *cdgh_;
    __m128i w0 = _mm_loadu_si128((const __m128i *)m), w1 = _mm_loadu_si128((const __m128i *)(m + 4)),
            w2 = _mm_loadu_si128((const __m128i *)(m + 8)), w3 = _mm_loadu_si128((const __m128i *)(m + 12));
    QSB_SHA_QUAD_FROM(0, w0, w1, w2, w3); QSB_SHA_QUAD_FROM(1, w1, w2, w3, w0);
    QSB_SHA_QUAD_FROM(2, w2, w3, w0, w1); QSB_SHA_QUAD_FROM(3, w3, w0, w1, w2);
    QSB_SHA_QUAD_NEXT(4, w0, w1, w2, w3); QSB_SHA_QUAD_NEXT(5, w1, w2, w3, w0);
    QSB_SHA_QUAD_NEXT(6, w2, w3, w0, w1); QSB_SHA_QUAD_NEXT(7, w3, w0, w1, w2);
    QSB_SHA_QUAD_NEXT(8, w0, w1, w2, w3); QSB_SHA_QUAD_NEXT(9, w1, w2, w3, w0);
    QSB_SHA_QUAD_NEXT(10, w2, w3, w0, w1); QSB_SHA_QUAD_NEXT(11, w3, w0, w1, w2);
    QSB_SHA_QUAD_W(12, w0); QSB_SHA_QUAD_W(13, w1); QSB_SHA_QUAD_W(14, w2); QSB_SHA_QUAD_W(15, w3);
    *abef_ = abef; *cdgh_ = cdgh;
}

__device__ void sha256_compress(uint32_t s[8], const uint32_t *m) {
    __m128i abef, cdgh;
    qsb_sha_pack(s, &abef, &cdgh);
    __m128i abef0 = abef, cdgh0 = cdgh;
    qsb_sha_rounds(&abef, &cdgh, m, 0);
    qsb_sha_unpack(_mm_add_epi32(abef, abef0), _mm_add_epi32(cdgh, cdgh0), s);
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
    /* ABEF and CDGH straight from the eight registers. Through an array, qsb_sha_pack would load as two vectors what
     * was stored a moment ago as eight words, and such a load waits until the stores have left the store buffer. */
    __m128i abef = _mm_set_epi32((int)a, (int)b, (int)e, (int)f), cdgh = _mm_set_epi32((int)c, (int)d, (int)g, (int)h);
    __m128i abef0, cdgh0;
    qsb_sha_pack(s, &abef0, &cdgh0);
    qsb_sha_rounds(&abef, &cdgh, m, q0);
    qsb_sha_unpack(_mm_add_epi32(abef, abef0), _mm_add_epi32(cdgh, cdgh0), out);
}

__device__ void sha256_compress_kw(uint32_t s[8], const uint32_t *kw) {
    __m128i abef, cdgh;
    qsb_sha_pack(s, &abef, &cdgh);
    __m128i abef0 = abef, cdgh0 = cdgh;
    for (int q = 0; q < 16; q++) QSB_SHA_QUAD_KW(abef, cdgh, _mm_loadu_si128((const __m128i *)(kw + 4 * q)));
    qsb_sha_unpack(_mm_add_epi32(abef, abef0), _mm_add_epi32(cdgh, cdgh0), s);
}

/* sha256_compress_kw for n blocks in a row on four states at once: s[k] takes kw[0], .., kw[n - 1]. One state alone
 * leaves the instructions' unit idle most of the time, since a round waits for the round before it; four states take
 * turns. */
#define QSB_SHA_KW_X4 1
static inline void sha256_compress_kw_x4(uint32_t (*s)[8], const uint32_t (*kw)[64], uint32_t n) {
    __m128i abef[4], cdgh[4], abef0[4], cdgh0[4];
    for (int k = 0; k < 4; k++) qsb_sha_pack(s[k], &abef[k], &cdgh[k]);
    for (uint32_t b = 0; b < n; b++) {
        for (int k = 0; k < 4; k++) { abef0[k] = abef[k]; cdgh0[k] = cdgh[k]; }
        for (int q = 0; q < 16; q++) {
            __m128i wk = _mm_loadu_si128((const __m128i *)(kw[b] + 4 * q)), wk_hi = _mm_shuffle_epi32(wk, 0x0E);
            for (int k = 0; k < 4; k++) {
                cdgh[k] = _mm_sha256rnds2_epu32(cdgh[k], abef[k], wk);
                abef[k] = _mm_sha256rnds2_epu32(abef[k], cdgh[k], wk_hi);
            }
        }
        for (int k = 0; k < 4; k++) { abef[k] = _mm_add_epi32(abef[k], abef0[k]); cdgh[k] = _mm_add_epi32(cdgh[k], cdgh0[k]); }
    }
    for (int k = 0; k < 4; k++) qsb_sha_unpack(abef[k], cdgh[k], s[k]);
}

#endif
