/* arm_neon.h, an emulation for tests: the few NEON and SHA-256 intrinsics that solver/sha256_armv8.h uses, in plain C,
 * so that the header's logic can be run on a machine that is not an ARM core:
 *
 *     g++ -O2 -std=gnu++17 -x c++ -DQSB_HOST_BUILD -DQSB_ARM_SHA -I tests/neon_emul -pthread -o search_armsha_cpu solver/search.cu
 *
 * tests/armsha_emulated.py makes that build and checks it. Not for a build on ARM, which has the compiler's own
 * arm_neon.h: this file refuses to compile there unless a test asks for it.
 *
 * Each of the four SHA-256 functions follows the instruction's pseudocode in the Arm A64 instruction set reference
 * (SHA256H, SHA256H2, SHA256SU0, SHA256SU1 and the shared function SHA256hash), statement by statement. A vector of 128
 * bits is four words, v[0] bits 31 to 0 and v[3] bits 127 to 96: Elem[x, e, 32] is x.v[e], and a load takes v[0] from
 * the lowest address.
 *
 * What a run with this file shows: that the C code around the intrinsics computes SHA-256, given that these functions
 * are what the instructions do. tests/neon_emul/check.cpp checks them the only way a machine without the
 * instructions can: SHA-256 written with them in the usual way gives the digests of hashlib. That pins down the two
 * compositions the header uses, the four rounds (SHA256H with SHA256H2) and the four schedule words (SHA256SU1 of
 * SHA256SU0); it does not compare a single instruction with a real core. tests/neon_emul/beside.cpp does, on a
 * machine that has them. And none of this says anything about speed.
 */
#ifndef QSB_NEON_EMUL_H
#define QSB_NEON_EMUL_H

/* QSB_NEON_EMUL_ON_ARM: the emulation is wanted on a machine with the instructions. The tests define it:
 * tests/armsha_emulated.py for its builds, and tests/neon_emul/beside.cpp, which reads this file after the compiler's
 * arm_neon.h, with every name defined here given another name, and compares the two. */
#if (defined(__aarch64__) || defined(__arm__) || defined(_M_ARM64)) && !defined(QSB_NEON_EMUL_ON_ARM)
#error "tests/neon_emul/arm_neon.h is an emulation for machines without NEON: do not put it on the include path of an ARM build"
#endif

#include <stdint.h>

#define QSB_NEON_EMUL 1
#ifndef __ARM_FEATURE_SHA2
#define __ARM_FEATURE_SHA2 1                 /* what sha256_armv8.h asks for */
#endif

/* A struct, not a compiler's vector type: code that uses an operator on a vector, which the real header would take,
 * does not compile here, so the solver's header keeps to the intrinsics. */
typedef struct { uint32_t v[4]; } uint32x4_t;

static inline uint32x4_t vld1q_u32(const uint32_t *p) {
    uint32x4_t r;
    for (int e = 0; e < 4; e++) r.v[e] = p[e];
    return r;
}

static inline void vst1q_u32(uint32_t *p, uint32x4_t a) {
    for (int e = 0; e < 4; e++) p[e] = a.v[e];
}

static inline uint32x4_t vaddq_u32(uint32x4_t a, uint32x4_t b) {
    uint32x4_t r;
    for (int e = 0; e < 4; e++) r.v[e] = a.v[e] + b.v[e];
    return r;
}

static inline uint32_t qsb_emul_ror(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

/* SHAchoose(x, y, z) = ((y EOR z) AND x) EOR z;  SHAmajority(x, y, z) = (x AND y) OR ((x OR y) AND z);
 * SHAhashSIGMA0(x) = ROR(x, 2) EOR ROR(x, 13) EOR ROR(x, 22);  SHAhashSIGMA1(x) = ROR(x, 6) EOR ROR(x, 11) EOR ROR(x, 25). */
static inline uint32_t qsb_emul_choose(uint32_t x, uint32_t y, uint32_t z) { return ((y ^ z) & x) ^ z; }
static inline uint32_t qsb_emul_majority(uint32_t x, uint32_t y, uint32_t z) { return (x & y) | ((x | y) & z); }
static inline uint32_t qsb_emul_SIGMA0(uint32_t x) { return qsb_emul_ror(x, 2) ^ qsb_emul_ror(x, 13) ^ qsb_emul_ror(x, 22); }
static inline uint32_t qsb_emul_SIGMA1(uint32_t x) { return qsb_emul_ror(x, 6) ^ qsb_emul_ror(x, 11) ^ qsb_emul_ror(x, 25); }

/* bits(128) SHA256hash(bits(128) x_in, bits(128) y_in, bits(128) w, boolean part1)
 *     x = x_in;  y = y_in;
 *     for e = 0 to 3
 *         chs = SHAchoose(y<31:0>, y<63:32>, y<95:64>);
 *         maj = SHAmajority(x<31:0>, x<63:32>, x<95:64>);
 *         tot = y<127:96> + SHAhashSIGMA1(y<31:0>) + chs + Elem[w, e, 32];
 *         x<127:96> = tot + x<127:96>;
 *         y<127:96> = tot + SHAhashSIGMA0(x<31:0>) + maj;
 *         <y, x> = ROL(y : x, 32);
 *     return (if part1 then x else y);
 * y : x is one number of 256 bits with y on top. Turned left by 32 bits, every word moves one place up and the top
 * word of y becomes the bottom word of x. */
static inline uint32x4_t qsb_emul_sha256hash(uint32x4_t x, uint32x4_t y, uint32x4_t w, int part1) {
    for (int e = 0; e < 4; e++) {
        uint32_t chs = qsb_emul_choose(y.v[0], y.v[1], y.v[2]);
        uint32_t maj = qsb_emul_majority(x.v[0], x.v[1], x.v[2]);
        uint32_t tot = y.v[3] + qsb_emul_SIGMA1(y.v[0]) + chs + w.v[e];
        x.v[3] = tot + x.v[3];
        y.v[3] = tot + qsb_emul_SIGMA0(x.v[0]) + maj;
        uint32_t top = y.v[3];
        y.v[3] = y.v[2]; y.v[2] = y.v[1]; y.v[1] = y.v[0]; y.v[0] = x.v[3];
        x.v[3] = x.v[2]; x.v[2] = x.v[1]; x.v[1] = x.v[0]; x.v[0] = top;
    }
    return part1 ? x : y;
}

/* SHA256H <Qd>, <Qn>, <Vm>.4S:  V[d] = SHA256hash(V[d], V[n], V[m], TRUE).
 * vsha256hq_u32(hash_abcd, hash_efgh, wk): hash_abcd is Qd, hash_efgh is Qn, wk is Vm. */
static inline uint32x4_t vsha256hq_u32(uint32x4_t hash_abcd, uint32x4_t hash_efgh, uint32x4_t wk) {
    return qsb_emul_sha256hash(hash_abcd, hash_efgh, wk, 1);
}

/* SHA256H2 <Qd>, <Qn>, <Vm>.4S:  V[d] = SHA256hash(V[n], V[d], V[m], FALSE).
 * vsha256h2q_u32(hash_efgh, hash_abcd, wk): hash_efgh is Qd, hash_abcd is Qn, wk is Vm. */
static inline uint32x4_t vsha256h2q_u32(uint32x4_t hash_efgh, uint32x4_t hash_abcd, uint32x4_t wk) {
    return qsb_emul_sha256hash(hash_abcd, hash_efgh, wk, 0);
}

/* SHA256SU0 <Vd>.4S, <Vn>.4S:
 *     operand1 = V[d];  operand2 = V[n];
 *     T = operand2<31:0> : operand1<127:32>;
 *     for e = 0 to 3
 *         elt = Elem[T, e, 32];
 *         elt = ROR(elt, 7) EOR ROR(elt, 18) EOR LSR(elt, 3);
 *         Elem[result, e, 32] = elt + Elem[operand1, e, 32];
 *     V[d] = result;
 * vsha256su0q_u32(w0_3, w4_7): w0_3 is Vd, w4_7 is Vn. */
static inline uint32x4_t vsha256su0q_u32(uint32x4_t w0_3, uint32x4_t w4_7) {
    const uint32_t T[4] = {w0_3.v[1], w0_3.v[2], w0_3.v[3], w4_7.v[0]};
    uint32x4_t result;
    for (int e = 0; e < 4; e++) {
        uint32_t elt = T[e];
        elt = qsb_emul_ror(elt, 7) ^ qsb_emul_ror(elt, 18) ^ (elt >> 3);
        result.v[e] = elt + w0_3.v[e];
    }
    return result;
}

/* SHA256SU1 <Vd>.4S, <Vn>.4S, <Vm>.4S:
 *     operand1 = V[d];  operand2 = V[n];  operand3 = V[m];
 *     T0 = operand3<31:0> : operand2<127:32>;
 *     T1 = operand3<127:64>;
 *     for e = 0 to 1
 *         elt = Elem[T1, e, 32];
 *         elt = ROR(elt, 17) EOR ROR(elt, 19) EOR LSR(elt, 10);
 *         elt = elt + Elem[operand1, e, 32] + Elem[T0, e, 32];
 *         Elem[result, e, 32] = elt;
 *     T1 = result<63:0>;
 *     for e = 2 to 3
 *         elt = Elem[T1, e - 2, 32];
 *         elt = ROR(elt, 17) EOR ROR(elt, 19) EOR LSR(elt, 10);
 *         elt = elt + Elem[operand1, e, 32] + Elem[T0, e, 32];
 *         Elem[result, e, 32] = elt;
 *     V[d] = result;
 * vsha256su1q_u32(tw0_3, w8_11, w12_15): tw0_3 is Vd, w8_11 is Vn, w12_15 is Vm. */
static inline uint32x4_t vsha256su1q_u32(uint32x4_t tw0_3, uint32x4_t w8_11, uint32x4_t w12_15) {
    const uint32_t T0[4] = {w8_11.v[1], w8_11.v[2], w8_11.v[3], w12_15.v[0]};
    uint32_t T1[2] = {w12_15.v[2], w12_15.v[3]};
    uint32x4_t result;
    for (int e = 0; e < 2; e++) {
        uint32_t elt = T1[e];
        elt = qsb_emul_ror(elt, 17) ^ qsb_emul_ror(elt, 19) ^ (elt >> 10);
        result.v[e] = elt + tw0_3.v[e] + T0[e];
    }
    T1[0] = result.v[0]; T1[1] = result.v[1];
    for (int e = 2; e < 4; e++) {
        uint32_t elt = T1[e - 2];
        elt = qsb_emul_ror(elt, 17) ^ qsb_emul_ror(elt, 19) ^ (elt >> 10);
        result.v[e] = elt + tw0_3.v[e] + T0[e];
    }
    return result;
}

#endif
