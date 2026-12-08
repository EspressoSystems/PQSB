/* check.cpp: SHA-256 of the messages on stdin, by several routes, for tests/armsha_emulated.py to compare with hashlib.
 *
 *     g++ -O2 -std=gnu++17 -I tests/neon_emul -o check_emul tests/neon_emul/check.cpp
 *     g++ -O2 -std=gnu++17 -I tests/neon_emul -DQSB_CHECK_HEADER='"../../solver/sha256_armv8.h"' -o check_header tests/neon_emul/check.cpp
 *
 * On a machine with the instructions (Apple silicon, 64-bit ARM with sha2) the same file builds without -I
 * tests/neon_emul and then checks the header on the real instructions; with it, -DQSB_NEON_EMUL_ON_ARM as well.
 *
 * stdin: one message a line, in hex. stdout, for each message, one line `route digest` for each route:
 *   plain       SHA-256 as FIPS 180-4 writes it, in C;
 *   emul        SHA-256 with the intrinsics in the usual way, four rounds and four schedule words at a time: this is the
 *               check of tests/neon_emul/arm_neon.h itself, and reads nothing of the solver;
 * and with QSB_CHECK_HEADER, the solver's header, through its functions:
 *   compress    sha256_compress on every block;
 *   from<k>     sha256_compress_from on every block with skip = k, 0 to 15: the working variables after the first k
 *               rounds are made here in C;
 *   kw          sha256_compress_kw on every block, from K + W made here in C;
 *   x4.<k>      sha256_compress_kw_x4: four states, k = 0 to 3, each after one block of 64 bytes k + 1, then the
 *               message's blocks for all four at once. The digest of 64 bytes k + 1 followed by the message.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <string>
#include <vector>
#include <arm_neon.h>

static const uint32_t K256[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
static const uint32_t IV[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};

#define ROR32(x, n) (((x) >> (n)) | ((x) << (32 - (n))))

/* ---- plain: FIPS 180-4, 6.2.2 */

/* W[0..63] of a block of 16 words. */
static void plain_schedule(const uint32_t *m, uint32_t W[64]) {
    for (int t = 0; t < 16; t++) W[t] = m[t];
    for (int t = 16; t < 64; t++) {
        uint32_t s0 = ROR32(W[t - 15], 7) ^ ROR32(W[t - 15], 18) ^ (W[t - 15] >> 3);
        uint32_t s1 = ROR32(W[t - 2], 17) ^ ROR32(W[t - 2], 19) ^ (W[t - 2] >> 10);
        W[t] = s1 + W[t - 7] + s0 + W[t - 16];
    }
}

/* Rounds t0 to t1 - 1 on the working variables v = (a, .., h). */
static void plain_rounds(uint32_t v[8], const uint32_t W[64], int t0, int t1) {
    uint32_t a = v[0], b = v[1], c = v[2], d = v[3], e = v[4], f = v[5], g = v[6], h = v[7];
    for (int t = t0; t < t1; t++) {
        uint32_t T1 = h + (ROR32(e, 6) ^ ROR32(e, 11) ^ ROR32(e, 25)) + ((e & f) ^ (~e & g)) + K256[t] + W[t];
        uint32_t T2 = (ROR32(a, 2) ^ ROR32(a, 13) ^ ROR32(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
        h = g; g = f; f = e; e = d + T1; d = c; c = b; b = a; a = T1 + T2;
    }
    v[0] = a; v[1] = b; v[2] = c; v[3] = d; v[4] = e; v[5] = f; v[6] = g; v[7] = h;
}

static void plain_compress(uint32_t s[8], const uint32_t *m) {
    uint32_t W[64], v[8];
    plain_schedule(m, W);
    for (int i = 0; i < 8; i++) v[i] = s[i];
    plain_rounds(v, W, 0, 64);
    for (int i = 0; i < 8; i++) s[i] += v[i];
}

/* ---- emul: the intrinsics in the usual way, with nothing of the solver */

static void emul_compress(uint32_t s[8], const uint32_t *m) {
    uint32x4_t abcd = vld1q_u32(s), efgh = vld1q_u32(s + 4);
    const uint32x4_t abcd0 = abcd, efgh0 = efgh;
    uint32x4_t w[16];                            /* w[q]: W[4q .. 4q + 3] */
    for (int q = 0; q < 16; q++) {
        if (q < 4) w[q] = vld1q_u32(m + 4 * q);
        else w[q] = vsha256su1q_u32(vsha256su0q_u32(w[q - 4], w[q - 3]), w[q - 2], w[q - 1]);
        const uint32x4_t wk = vaddq_u32(w[q], vld1q_u32(K256 + 4 * q)), before = abcd;
        abcd = vsha256hq_u32(abcd, efgh, wk);
        efgh = vsha256h2q_u32(efgh, before, wk);
    }
    vst1q_u32(s, vaddq_u32(abcd, abcd0));
    vst1q_u32(s + 4, vaddq_u32(efgh, efgh0));
}

/* ---- the solver's header */

#ifdef QSB_CHECK_HEADER
#define __device__
#include QSB_CHECK_HEADER
#endif

/* The padded message as blocks of 16 big-endian words; `before`: bytes hashed in front of it, a multiple of 64. */
static std::vector<uint32_t> blocks_of(const std::vector<uint8_t> &msg, uint64_t before) {
    std::vector<uint8_t> p(msg);
    const uint64_t bits = 8 * (before + msg.size());
    p.push_back(0x80);
    while (p.size() % 64 != 56) p.push_back(0);
    for (int i = 7; i >= 0; i--) p.push_back((uint8_t)(bits >> (8 * i)));
    std::vector<uint32_t> w(p.size() / 4);
    for (size_t i = 0; i < w.size(); i++)
        w[i] = ((uint32_t)p[4 * i] << 24) | ((uint32_t)p[4 * i + 1] << 16) | ((uint32_t)p[4 * i + 2] << 8) | p[4 * i + 3];
    return w;
}

static void say(const char *route, int k, const uint32_t s[8]) {
    if (k >= 0) printf("%s%d", route, k); else printf("%s", route);
    printf(" %08x%08x%08x%08x%08x%08x%08x%08x\n", s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]);
}

int main() {
    std::string line;
    int c;
    while (1) {
        line.clear();
        while ((c = getchar()) != EOF && c != '\n') line.push_back((char)c);
        if (c == EOF && line.empty()) break;
        std::vector<uint8_t> msg(line.size() / 2);
        for (size_t i = 0; i < msg.size(); i++) msg[i] = (uint8_t)strtoul(line.substr(2 * i, 2).c_str(), NULL, 16);
        const std::vector<uint32_t> w = blocks_of(msg, 0);
        const size_t nb = w.size() / 16;
        uint32_t s[8];

        memcpy(s, IV, sizeof s);
        for (size_t b = 0; b < nb; b++) plain_compress(s, &w[16 * b]);
        say("plain", -1, s);

        memcpy(s, IV, sizeof s);
        for (size_t b = 0; b < nb; b++) emul_compress(s, &w[16 * b]);
        say("emul", -1, s);

#ifdef QSB_CHECK_HEADER
        memcpy(s, IV, sizeof s);
        for (size_t b = 0; b < nb; b++) sha256_compress(s, &w[16 * b]);
        say("compress", -1, s);

        for (int skip = 0; skip < 16; skip++) {
            memcpy(s, IV, sizeof s);
            for (size_t b = 0; b < nb; b++) {
                uint32_t W[64], v[8], out[8];
                plain_schedule(&w[16 * b], W);
                memcpy(v, s, sizeof v);
                plain_rounds(v, W, 0, skip);
                sha256_compress_from(out, s, v, skip, &w[16 * b]);
                memcpy(s, out, sizeof s);
            }
            say("from", skip, s);
        }

        memcpy(s, IV, sizeof s);
        for (size_t b = 0; b < nb; b++) {
            uint32_t W[64], kw[64];
            plain_schedule(&w[16 * b], W);
            for (int t = 0; t < 64; t++) kw[t] = K256[t] + W[t];
            sha256_compress_kw(s, kw);
        }
        say("kw", -1, s);

#ifdef QSB_SHA_KW_X4
        {
            const std::vector<uint32_t> w2 = blocks_of(msg, 64);
            const size_t n2 = w2.size() / 16;
            std::vector<uint32_t> kw(64 * n2 + 64);
            for (size_t b = 0; b < n2; b++) {
                uint32_t W[64];
                plain_schedule(&w2[16 * b], W);
                for (int t = 0; t < 64; t++) kw[64 * b + t] = K256[t] + W[t];
            }
            uint32_t s4[4][8], t4[4][8];
            for (int k = 0; k < 4; k++) {
                uint32_t first[16];
                for (int i = 0; i < 16; i++) first[i] = 0x01010101u * (uint32_t)(k + 1);
                memcpy(s4[k], IV, sizeof s4[k]);
                plain_compress(s4[k], first);
            }
            memcpy(t4, s4, sizeof t4);
            sha256_compress_kw_x4(t4, (const uint32_t (*)[64])kw.data(), 0);
            if (memcmp(t4, s4, sizeof t4)) { fprintf(stderr, "sha256_compress_kw_x4 with no block changed a state\n"); return 1; }
            sha256_compress_kw_x4(s4, (const uint32_t (*)[64])kw.data(), (uint32_t)n2);
            for (int k = 0; k < 4; k++) say("x4.", k, s4[k]);
        }
#endif
#endif
    }
    return 0;
}
