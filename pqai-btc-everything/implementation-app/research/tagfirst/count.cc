// The count for a tag-first schedule (ilock.py has the notation): how many draws of the signer's openings leave
// how many arrangements to a party that has seen the spend.
//   ./count SCHED SIZES N RUNS SEED CAP [BEST]
// A draw is h distinct pool entries, one a position. The signer looks for a tag entry for every group; a draw with
// none counts under 0. A forger has the h openings and the tags of the spend, and may put the openings in any order
// and aim the groups at the tags in any order: the count is the number of such arrangements that the script's index
// arithmetic accepts, the signer's own among them, up to CAP + 1. With BEST the signer takes, of all the tag
// choices that fit, the one that leaves the fewest. Prints the histogram of the count.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <random>
typedef unsigned __int128 M;
static int n, H, E, G, CAP, BEST;
static char typ[32]; static int grp[32], cpy[32], above[32], pos[32];
static int msize[4], cp[4][3], lastev[4], tev[4]; static char kind[4]; static bool inner[4];
static inline int pc(M x) { return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64)); }
static inline int rnk(M alive, int o) { return pc(alive & (((M)1 << o) - 1)); }
static inline int sel(M alive, int R) {
    if (R < 0) return -1;
    uint64_t lo = (uint64_t)alive, hi = (uint64_t)(alive >> 64); int c = __builtin_popcountll(lo);
    if (R < c) { for (;;) { int b = __builtin_ctzll(lo); if (!R) return b; lo &= lo - 1; R--; } }
    R -= c; if (R >= __builtin_popcountll(hi)) return -1;
    for (;;) { int b = __builtin_ctzll(hi); if (!R) return 64 + b; hi &= hi - 1; R--; }
}
static inline int joinw(int g, const int* w) {
    int a = w[cp[g][0]], b = w[cp[g][1]];
    if (kind[g] == '2') return a > b ? a - b : b - a;
    int c = w[cp[g][2]]; return kind[g] == '3' ? a + b - c : a - b + c;
}
static void parse(const char* sched, const char* sizes) {
    int st[32][2], sp = 0; E = 0; H = 0; G = 0;
    for (const char* c = sched; *c; c++) {
        if (*c >= 'A' && *c <= 'D') {
            int g = *c - 'A'; if (g + 1 > G) G = g + 1; kind[g] = sizes[g]; msize[g] = sizes[g] == '2' ? 2 : 3;
            for (int j = 0; j < msize[g]; j++) { st[sp][0] = g; st[sp][1] = j; sp++; }
            typ[E] = 'T'; grp[E] = g; above[E] = sp; tev[g] = E; E++;
        } else if (*c == 'l') {
            sp--; typ[E] = 'l'; grp[E] = st[sp][0]; cpy[E] = st[sp][1]; above[E] = sp; pos[E] = H; cp[grp[E]][cpy[E]] = H; lastev[grp[E]] = E; H++; E++;
        } else { typ[E] = 'f'; grp[E] = -1; above[E] = sp; pos[E] = H; H++; E++; }
    }
    if (sp) { fprintf(stderr, "bad schedule\n"); exit(1); }
    for (int g = 0; g < G; g++) { inner[g] = true; for (int k = tev[g] + 1; k < lastev[g]; k++) if (typ[k] == 'T') inner[g] = false; }
}
// ---- the forger
static int openv[12], tagv[4]; static long found;
static void forge(int i, M alive, unsigned usedo, unsigned usedt, int* w, int* trank) {
    if (found > CAP) return;
    if (i == E) { found++; return; }
    if (typ[i] == 'T') {
        int g = grp[i];
        for (int k = 0; k < G; k++) if (!(usedt >> k & 1)) {
            int t = tagv[k]; if (!(alive >> t & 1)) continue;
            trank[g] = rnk(alive, t) + above[i]; forge(i + 1, alive & ~((M)1 << t), usedo, usedt | 1u << k, w, trank);
        }
        return;
    }
    int p = pos[i];
    if (typ[i] == 'l' && i == lastev[grp[i]]) {                       // the group's last index is fixed by its tag
        int g = grp[i], X = trank[g], cand[2], nc = 1;
        int b = w[cp[g][1]];
        if (kind[g] == '2') { cand[0] = b + X; if (X) { cand[1] = b - X; nc = 2; } }
        else { int c = w[cp[g][2]]; cand[0] = kind[g] == '3' ? X - b + c : X + b - c; }
        for (int q = 0; q < nc; q++) {
            int o = sel(alive, cand[q] - above[i]); if (o < 0) continue;
            for (int k = 0; k < H; k++) if (openv[k] == o && !(usedo >> k & 1)) {
                w[p] = cand[q]; forge(i + 1, alive & ~((M)1 << o), usedo | 1u << k, usedt, w, trank);
            }
        }
        return;
    }
    for (int k = 0; k < H; k++) if (!(usedo >> k & 1)) {
        int o = openv[k]; w[p] = rnk(alive, o) + above[i];
        forge(i + 1, alive & ~((M)1 << o), usedo | 1u << k, usedt, w, trank);
    }
}
// ---- the signer
static int bypos[12]; static M isopen; static int best; static bool any;
static void leaf(const int* tags) {
    for (int g = 0; g < G; g++) tagv[g] = tags[g];
    for (int k = 0; k < H; k++) openv[k] = bypos[k];
    int w[12], tr[4]; found = 0; forge(0, n == 128 ? ~(M)0 : (((M)1 << n) - 1), 0, 0, w, tr);
    if (!any || found < best) best = (int)found; any = true;
}
static bool solve(int i, M alive, int* w, int* trank, int* tags) {     // true: stop the search
    if (i == E) { leaf(tags); return !BEST || best <= 1; }
    if (typ[i] == 'T') {
        int g = grp[i], cands[130], nc = 0;
        if (inner[g]) {
            M pp = alive; int r0[3], oo[3], ab[3], m = msize[g];
            for (int k = i + 1; k <= lastev[g]; k++) { int o = bypos[pos[k]]; if (typ[k] == 'l') { r0[cpy[k]] = rnk(pp, o); oo[cpy[k]] = o; ab[cpy[k]] = above[k]; } pp &= ~((M)1 << o); }
            for (int mask = 0; mask < (1 << m); mask++) {
                int ww[12]; for (int q = 0; q < m; q++) ww[cp[g][q]] = r0[q] - (mask >> q & 1) + ab[q];
                int t = sel(alive, joinw(g, ww) - above[i]); if (t < 0 || (isopen >> t & 1)) continue;
                bool ok = true; for (int q = 0; q < m; q++) if ((t < oo[q]) != (bool)(mask >> q & 1)) ok = false;
                if (ok) cands[nc++] = t;
            }
        } else for (int t = 0; t < n; t++) if ((alive >> t & 1) && !(isopen >> t & 1)) cands[nc++] = t;
        for (int c = 0; c < nc; c++) {
            int t = cands[c]; trank[g] = rnk(alive, t) + above[i]; tags[g] = t;
            if (solve(i + 1, alive & ~((M)1 << t), w, trank, tags)) return true;
        }
        return false;
    }
    int o = bypos[pos[i]]; w[pos[i]] = rnk(alive, o) + above[i];
    if (typ[i] == 'l' && i == lastev[grp[i]] && joinw(grp[i], w) != trank[grp[i]]) return false;
    return solve(i + 1, alive & ~((M)1 << o), w, trank, tags);
}
int main(int argc, char** argv) {
    parse(argv[1], argv[2]); n = atoi(argv[3]); long runs = atol(argv[4]); std::mt19937_64 rng(atol(argv[5])); CAP = atoi(argv[6]); BEST = argc > 7 && atoi(argv[7]);
    static long hist[64]; int perm[128]; long alive_runs = 0;
    for (long r = 0; r < runs; r++) {
        for (int j = 0; j < n; j++) perm[j] = j;
        isopen = 0;
        for (int k = 0; k < H; k++) { int j = k + rng() % (n - k); int t = perm[k]; perm[k] = perm[j]; perm[j] = t; bypos[k] = perm[k]; isopen |= (M)1 << perm[k]; }
        int w[12], tr[4], tags[4]; any = false; best = 0;
        solve(0, n == 128 ? ~(M)0 : (((M)1 << n) - 1), w, tr, tags);
        if (!any) hist[0]++; else { hist[best > CAP ? CAP + 1 : best]++; alive_runs++; }
    }
    printf("%s %s N=%d H=%d runs=%ld alive=%ld hist", argv[1], argv[2], n, H, runs, alive_runs);
    for (int c = 0; c <= CAP + 1; c++) printf(" %d:%ld", c, hist[c]);
    printf("\n");
}
