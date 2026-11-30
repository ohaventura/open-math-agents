// h3search2: same search and same completeness argument as h3search.c (read that header first),
// faster case A. For a modulus m and a residue r = T1 mod m, which exponents k give 2^k - T1 an
// e-th power residue mod m depends only on (m, r, e). Precompute it as a 256-bit set of k
// (KM[modulus][type][r]); then for each base a the surviving k are, per type, an AND of one 256-bit
// word per modulus. Survivors go to the same file format and are re-checked exactly by h3verify.py.
// Moduli: 27, 16, 25 and every prime < PMAX at which the type is restricted (p = 1 mod 3 for cubes,
// every odd p for 4th powers, p = 1 mod 5 for 5th powers).
// Usage: h3search2 K odd threads survivors_file      (K <= 255)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
#include <malloc.h>
typedef unsigned long long u64;
typedef u64 v4 __attribute__((vector_size(32)));

#define PMAX 700
#define MAXM 128
static int NM, MODS[MAXM];
static v4 *KM[MAXM][3];               // KM[i][t] is an array of m sets, indexed by T1 mod m
static int NL[3], L[3][MAXM];         // moduli that restrict type t
static unsigned short *PWT[2][MAXM];  // PWT[e-4][i][x] = x^e mod m (e = 4, 5)
static int K, ODD;
static FILE *out; static u64 nsurv = 0;

static u64 pw(u64 b, u64 e, u64 m) { u64 r = 1 % m; b %= m; while (e) { if (e & 1) r = r * b % m; b = b * b % m; e >>= 1; } return r; }
static int isprime(u64 n) { if (n < 2) return 0; for (u64 d = 2; d * d <= n; d++) if (n % d == 0) return 0; return 1; }
static int bitlen(u64 a) { int l = 0; while (a) { l++; a >>= 1; } return l; }
static v4 range_mask(int lo, int hi) { v4 r = {0, 0, 0, 0}; for (int k = lo; k <= hi; k++) r[k >> 6] |= 1ULL << (k & 63); return r; }
static int nz(v4 x) { return (x[0] | x[1] | x[2] | x[3]) != 0; }

static void survivor(u64 a, int e, int k, int mask) {
    #pragma omp critical
    { nsurv++; fprintf(out, "%llu %d %d %d\n", a, e, k, mask); }
}

// ---- case B (rare: T1 = a^p, p >= 7 prime), per-k loop as in h3search.c ----
#define NQ 4
static int NPP, PP[64]; static u64 QQ[64][NQ]; static u64 Q2[64][NQ][256];
static void run_B(u64 a, int e) {
    int r[MAXM]; u64 rq[64][NQ];
    for (int i = 0; i < NM; i++) r[i] = (int)pw(a, e, MODS[i]);
    for (int j = 0; j < NPP; j++) for (int t = 0; t < NQ; t++) rq[j][t] = pw(a, e, QQ[j][t]);
    int k0 = e * (bitlen(a) - 1) + 1; if (k0 < 3) k0 = 3;
    for (int k = k0; k <= K; k++) {
        int mask = 0;
        for (int t = 0; t < 3; t++) {
            int ok = 1;
            for (int j = 0; j < NL[t] && ok; j++) { int i = L[t][j]; if (!((KM[i][t][r[i]][k >> 6] >> (k & 63)) & 1)) ok = 0; }
            if (ok) mask |= 1 << t;
        }
        if (mask) { survivor(a, e, k, mask); continue; }
        for (int j = 0; j < NPP; j++) {
            int ok = 1;
            for (int t = 0; t < NQ && ok; t++) { u64 q = QQ[j][t], v = (Q2[j][t][k] + q - rq[j][t]) % q; if (v && pw(v, (q - 1) / PP[j], q) != 1) ok = 0; }
            if (ok) { survivor(a, e, k, 8 + j); break; }
        }
    }
}

int main(int argc, char **argv) {
    K = atoi(argv[1]); ODD = atoi(argv[2]); omp_set_num_threads(atoi(argv[3])); out = fopen(argv[4], "w");
    if (K > 255) { fprintf(stderr, "K <= 255\n"); return 2; }
    double t0 = omp_get_wtime();
    // moduli
    int base[] = {27, 16, 25};
    for (int j = 0; j < 3; j++) MODS[NM++] = base[j];
    for (int p = 3; p < PMAX; p++) if (isprime(p) && (p % 3 == 1 || p % 5 == 1 || p % 4 == 1 || p < 100)) MODS[NM++] = p;
    if (NM > MAXM) { fprintf(stderr, "too many moduli\n"); return 2; }
    for (int i = 0; i < NM; i++) {
        int m = MODS[i]; unsigned char *res[3];
        for (int t = 0; t < 3; t++) { res[t] = calloc(m, 1); for (int x = 0; x < m; x++) res[t][pw(x, 3 + t, m)] = 1; }
        for (int t = 0; t < 3; t++) {
            int cnt = 0; for (int x = 0; x < m; x++) cnt += res[t][x];
            KM[i][t] = _aligned_malloc(sizeof(v4) * m, 32); memset(KM[i][t], 0, sizeof(v4) * m);
            for (int r = 0; r < m; r++) for (int k = 0; k <= K; k++) {
                int v = ((int)pw(2, k, m) - r) % m; if (v < 0) v += m;
                if (res[t][v]) KM[i][t][r][k >> 6] |= 1ULL << (k & 63);
            }
            if (cnt < m) L[t][NL[t]++] = i;          // only moduli that restrict this type
        }
        for (int e = 0; e < 2; e++) { PWT[e][i] = malloc(2 * m); for (int x = 0; x < m; x++) PWT[e][i][x] = (unsigned short)pw(x, 4 + e, m); }
        for (int t = 0; t < 3; t++) free(res[t]);
    }
    fprintf(stderr, "moduli %d (cube %d, 4th %d, 5th %d)\n", NM, NL[0], NL[1], NL[2]);
    v4 RANGE[2][64];
    for (int e = 0; e < 2; e++) for (int bl = 1; bl < 64; bl++) { int k0 = (4 + e) * (bl - 1) + 1; if (k0 < 3) k0 = 3; RANGE[e][bl] = k0 <= K ? range_mask(k0, K) : (v4){0, 0, 0, 0}; }

    // case A
    u64 step = ODD ? 2 : 1, amax = 1;
    while (4 * (bitlen(amax + 1) - 1) + 1 <= K) amax = 2 * amax + 1;     // all a with 4(bitlen-1)+1 <= K
    u64 nA = amax / step + 1, CH = 1 << 16;
    #pragma omp parallel
    {
        int am[MAXM];
        #pragma omp for schedule(dynamic, 1)
        for (long long c = 0; c < (long long)((nA + CH - 1) / CH); c++) {
            u64 i0 = c * CH, i1 = i0 + CH < nA ? i0 + CH : nA, a = 1 + i0 * step;
            for (int i = 0; i < NM; i++) am[i] = (int)(a % MODS[i]);
            for (u64 ii = i0; ii < i1; ii++, a += step) {
                int bl = bitlen(a);
                for (int e = 0; e < 2; e++) {
                    v4 rg = RANGE[e][bl];
                    if (!nz(rg)) continue;
                    v4 any = {0, 0, 0, 0}, per[3];
                    for (int t = 0; t < 3; t++) {
                        v4 acc = rg;
                        for (int j = 0; j < NL[t]; j++) {
                            int i = L[t][j]; acc &= KM[i][t][PWT[e][i][am[i]]];
                            if ((j & 3) == 3 && !nz(acc)) break;
                        }
                        per[t] = acc; any |= acc;
                    }
                    if (nz(any)) for (int k = 0; k <= K; k++) if ((any[k >> 6] >> (k & 63)) & 1) {
                        int mask = 0; for (int t = 0; t < 3; t++) if ((per[t][k >> 6] >> (k & 63)) & 1) mask |= 1 << t;
                        survivor(a, 4 + e, k, mask);
                    }
                }
                for (int i = 0; i < NM; i++) { am[i] += (int)step; if (am[i] >= MODS[i]) am[i] -= MODS[i]; }
            }
        }
    }
    double tA = omp_get_wtime() - t0;
    // case B
    for (int p = 7; p <= K; p++) if (isprime(p)) {
        PP[NPP] = p; int t = 0;
        for (u64 q = 2 * p + 1; t < NQ; q += 2 * p) if (isprime(q)) { QQ[NPP][t] = q; for (int k = 0; k <= K; k++) Q2[NPP][t][k] = pw(2, k, q); t++; }
        NPP++;
    }
    for (int p = 7; p <= K; p++) if (isprime(p)) {
        u64 bmax = 1; while ((u64)p * (bitlen(bmax + 1) - 1) + 1 <= (u64)K) bmax++;
        #pragma omp parallel for schedule(dynamic, 256)
        for (long long i = 0; i < (long long)(bmax / step + 1); i++) { u64 a = 1 + i * step; if (a <= bmax) run_B(a, p); }
    }
    fclose(out);
    printf("K=%d odd=%d survivors=%llu  caseA %.1fs  total %.1fs\n", K, ODD, nsurv, tA, omp_get_wtime() - t0);
    return 0;
}
