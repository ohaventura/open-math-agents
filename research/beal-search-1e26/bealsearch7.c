// Version 3 of the exhaustive Beal search. Same case split as version 2 (see bealsearch2.c):
//   1. c in Q, a, b cubes        (divisor method on c)
//   2. c in Q, a summand in Q     (pairs q1 < c in Q; test c - q1 in P)
//   3a. c cube, a, b in Q         (pairs q1 <= q2 in Q; test q1 + q2 cube, <= N)
//   3b. c cube, summand q in Q, other a cube   (divisor method on q)
// The pair loops (2, 3a) use only precomputed 32-bit residues of each q in Q:
//   r1 = q mod M1, M1 = 575757 = 7*9*13*19*37  -> exact table of cube residues (density ~0.7%)
//   r2 = q mod M2 (prime ~2^26) and the low 32 bits -> two bitsets of Q residues (Q-membership filter)
// Survivors are re-tested exactly (integer cube root / binary search in Q), so filters only speed up.
// Usage: bealsearch3 E threads [Elow]   (searches c <= 10^E; Elow: also print counts for each 10^k, k>=Elow)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>
#include <immintrin.h>
typedef unsigned __int128 u128;
typedef unsigned long long u64;
typedef unsigned int u32;

#define M1 575757u
#define M2 67108859u            /* prime < 2^26 */
#define LOBITS 27
#define M4 512720u               /* 16*5*13*17*29 */
#define M5 349525u               /* 25*11*31*41 */
#define M7 1048573u              /* prime ~2^20, residue bitset of S7 */
static u64 T3[(M1 >> 6) + 1], T4[(M4 >> 6) + 1], T5[(M5 >> 6) + 1], T7[(M7 >> 6) + 1];
static u32 *R4, *R5, *R7;
static u128 *S7; static size_t nS7;
#define NMOD 15
static const u32 MODS[NMOD] = {5,7,9,11,13,16,17,19,25,29,31,37,41,43,61};
static unsigned char *RS[NMOD];                 // residues of Q mod MODS[k]
static u64 MASK[3][NMOD];                       // [type: 0 cube, 1 fourth, 2 fifth][k]; all-ones = no constraint
     // all b^e <= N with e prime >= 7, b >= 2 (sorted, unique)
static u64 iroot(u128 v, int k) { u64 r = (u64)powl((long double)v, 1.0L / k); if (r > 2) r -= 2; else r = 0;
  for (;;) { u128 t = 1; int over = 0; for (int i = 0; i < k; i++) { t *= (r + 1); if (t > v) { over = 1; break; } } if (over) break; r++; } return r; }
static int is_pow(u128 v, int k) { u64 r = iroot(v, k); u128 t = 1; for (int i = 0; i < k; i++) t *= r; return t == v; }
static int in_S7(u128 v) { size_t L = 0, R = nS7; while (L < R) { size_t M = (L + R) / 2; if (S7[M] < v) L = M + 1; else R = M; } return L < nS7 && S7[L] == v; }
static unsigned char CR[M1];
static u64 *B2, *BL;            // bitsets: Q residues mod M2, Q low LOBITS bits
static u128 N;
static u128 *QV; static u32 *R1, *R2, *LO; static u64 *QB; static unsigned char *QE_; static size_t nQ;
static u64 nsol = 0, ncop = 0, cnt[4] = {0};
static FILE *out;

static int cmpq(const void *x, const void *y) { u128 a = *(const u128 *)x, b = *(const u128 *)y; return a < b ? -1 : a > b; }
static void pr(char *s, u128 x) { char t[48]; int i = 0; if (!x) { strcpy(s, "0"); return; } while (x) { t[i++] = '0' + (int)(x % 10); x /= 10; } for (int j = 0; j < i; j++) s[j] = t[i - 1 - j]; s[i] = 0; }
static u128 gcd128(u128 a, u128 b) { while (b) { u128 r = a % b; a = b; b = r; } return a; }
static u64 icbrt(u128 v) { u64 r = (u64)cbrtl((long double)v); if (r > 2) r -= 2; else r = 0; while ((u128)(r + 1) * (r + 1) * (r + 1) <= v) r++; while (r && (u128)r * r * r > v) r--; return r; }
static int is_cube(u128 v) { u64 r = icbrt(v); return (u128)r * r * r == v; }
static u128 isqrt128(u128 v) { u128 r = (u128)sqrtl((long double)v); if (r > 2) r -= 2; else r = 0; while ((r + 1) * (r + 1) <= v) r++; while (r && r * r > v) r--; return r; }
static int in_Q(u128 v) { size_t L = 0, R = nQ; while (L < R) { size_t M = (L + R) / 2; if (QV[M] < v) L = M + 1; else R = M; } return L < nQ && QV[L] == v; }
static inline int bit(const u64 *b, u64 i) { return (b[i >> 6] >> (i & 63)) & 1; }

static void report(u128 a, u128 b, u128 c, int cs) {
    if (a > b) { u128 t = a; a = b; b = t; }
    int cop = gcd128(a, b) == 1;
    char sa[48], sb[48], sc[48]; pr(sa, a); pr(sb, b); pr(sc, c);
    #pragma omp critical
    {
        nsol++; cnt[cs - 1]++;
        if (cop) { ncop++; printf("*** COPRIME SOLUTION (case %d): %s + %s = %s\n", cs, sa, sb, sc); fflush(stdout); }
        fprintf(out, "%d %s %s %s %s\n", cs, cop ? "COPRIME" : "shared", sa, sb, sc);
    }
}
static int factor(u64 n, u64 *p, int *e) { int k = 0; for (u64 d = 2; d * d <= n; d++) if (n % d == 0) { p[k] = d; e[k] = 0; while (n % d == 0) { n /= d; e[k]++; } k++; } if (n > 1) { p[k] = n; e[k++] = 1; } return k; }
// divisors of base^exp that are <= lim
static size_t divisors(u64 base, int exp, u128 lim, u128 *D, size_t cap) {
    u64 p[32]; int e[32]; int k = factor(base, p, e);
    size_t n = 1; D[0] = 1;
    for (int i = 0; i < k; i++) {
        size_t cur = n; u128 pw = 1;
        for (int j = 1; j <= e[i] * exp; j++) {
            if (pw > lim / p[i]) break;
            pw *= p[i];
            for (size_t t = 0; t < cur; t++) { if (D[t] > lim / pw) continue; if (n >= cap) { fprintf(stderr, "divisor cap\n"); exit(3); } D[n++] = D[t] * pw; }
        }
    }
    return n;
}

int main(int argc, char **argv) {
    int E = atoi(argv[1]); omp_set_num_threads(atoi(argv[2]));
    N = 1; for (int i = 0; i < E; i++) N *= 10;
    double t0 = omp_get_wtime();
    // Q with a representation (base, exp)
    size_t cap = 1 << 16; u128 *tv = malloc(cap * 16); u64 *tb = malloc(cap * 8); unsigned char *te = malloc(cap); size_t n = 0;
    for (int e = 4; e < 128; e++) {
        if (((u128)1 << e) > N) break;
        for (u64 b = 2; ; b++) {
            u128 v = 1; int over = 0;
            for (int k = 0; k < e; k++) { if (v > N / b) { over = 1; break; } v *= b; }
            if (over || v > N) break;
            if (is_cube(v)) continue;
            if (n == cap) { cap *= 2; tv = realloc(tv, cap * 16); tb = realloc(tb, cap * 8); te = realloc(te, cap); }
            tv[n] = v; tb[n] = b; te[n] = e; n++;
        }
    }
    // sort by value (index sort)
    size_t *ix = malloc(n * sizeof(size_t)); for (size_t i = 0; i < n; i++) ix[i] = i;
    // simple: sort pairs (value, index)
    typedef struct { u128 v; size_t i; } VI; VI *vi = malloc(n * sizeof(VI)); for (size_t i = 0; i < n; i++) { vi[i].v = tv[i]; vi[i].i = i; }
    qsort(vi, n, sizeof(VI), cmpq);
    QV = malloc(n * 16); QB = malloc(n * 8); QE_ = malloc(n); nQ = 0;
    for (size_t i = 0; i < n; i++) if (!nQ || vi[i].v != QV[nQ - 1]) { QV[nQ] = vi[i].v; QB[nQ] = tb[vi[i].i]; QE_[nQ] = te[vi[i].i]; nQ++; }
    free(vi); free(tv); free(tb); free(te); free(ix);
    R1 = malloc(nQ * 4); R2 = malloc(nQ * 4); LO = malloc(nQ * 4);
    B2 = calloc((M2 >> 6) + 1, 8); BL = calloc((1u << LOBITS) / 64, 8);
    for (size_t i = 0; i < nQ; i++) {
        R1[i] = (u32)(QV[i] % M1); R2[i] = (u32)(QV[i] % M2); LO[i] = (u32)((u64)QV[i] & ((1u << LOBITS) - 1));
        B2[R2[i] >> 6] |= 1ULL << (R2[i] & 63); BL[LO[i] >> 6] |= 1ULL << (LO[i] & 63);
    }
    for (u64 r = 0; r < M1; r++) CR[(r * r % M1) * r % M1] = 1;
    for (u64 r = 0; r < M1; r++) if (CR[r]) T3[r >> 6] |= 1ULL << (r & 63);
    for (u64 r = 0; r < M4; r++) { u64 x = r * r % M4; x = x * x % M4; T4[x >> 6] |= 1ULL << (x & 63); }
    for (u64 r = 0; r < M5; r++) { u64 x = r * r % M5; x = x * x % M5; x = x * r % M5; T5[x >> 6] |= 1ULL << (x & 63); }
    { size_t c7 = 1024; S7 = malloc(c7 * 16); nS7 = 0;
      int pe[] = {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127};
      for (int k = 0; k < 28; k++) { int e = pe[k]; if (((u128)1 << e) > N) break;
        for (u64 b = 2; ; b++) { u128 v = 1; int over = 0; for (int i = 0; i < e; i++) { if (v > N / b) { over = 1; break; } v *= b; } if (over || v > N) break;
          if (nS7 == c7) { c7 *= 2; S7 = realloc(S7, c7 * 16); } S7[nS7++] = v; } }
      qsort(S7, nS7, 16, cmpq); size_t w = 0; for (size_t i = 0; i < nS7; i++) if (!w || S7[i] != S7[w-1]) S7[w++] = S7[i]; nS7 = w;
      for (size_t i = 0; i < nS7; i++) { u32 r = (u32)(S7[i] % M7); T7[r >> 6] |= 1ULL << (r & 63); } }
    R4 = malloc(nQ * 4); R5 = malloc(nQ * 4); R7 = malloc(nQ * 4);
    for (size_t i = 0; i < nQ; i++) { R4[i] = (u32)(QV[i] % M4); R5[i] = (u32)(QV[i] % M5); R7[i] = (u32)(QV[i] % M7); }
    {
      int use[3][NMOD] = {{0}}; int ex[3] = {3, 4, 5};
      u32 cm[] = {7,9,13,19,31,37,43}, fm[] = {16,5,13,17,29,37,41}, vm[] = {11,25,31,41,61};
      for (int k = 0; k < NMOD; k++) {
        for (unsigned t = 0; t < 7; t++) { if (MODS[k] == cm[t]) use[0][k] = 1; if (MODS[k] == fm[t]) use[1][k] = 1; }
        for (unsigned t = 0; t < 5; t++) if (MODS[k] == vm[t]) use[2][k] = 1;
      }
      for (int ty = 0; ty < 3; ty++) for (int k = 0; k < NMOD; k++) {
        if (!use[ty][k]) { MASK[ty][k] = ~0ULL; continue; }
        u64 mk = 0;
        for (u32 x = 0; x < MODS[k]; x++) { u64 p = 1; for (int i = 0; i < ex[ty]; i++) p = p * x % MODS[k]; mk |= 1ULL << p; }
        MASK[ty][k] = mk;
      }
      for (int k = 0; k < NMOD; k++) { RS[k] = malloc(nQ + 8); for (size_t i = 0; i < nQ; i++) RS[k][i] = (unsigned char)(QV[i] % MODS[k]); }
    }
    fprintf(stderr, "|S7|=%zu\n", nS7);
    fprintf(stderr, "N=10^%d |Q|=%zu (%.1fs)\n", E, nQ, omp_get_wtime() - t0);
    char fn[64]; sprintf(fn, "solutions7_1e%d.txt", E); out = fopen(fn, "w");

    // cases 1 and 3b (divisor methods); only divisors d <= 2*q^(1/3)+2 are needed
    #pragma omp parallel
    {
        size_t dcap = 1 << 24; u128 *D = malloc(dcap * 16);
        #pragma omp for schedule(dynamic, 64)
        for (long long i = 0; i < (long long)nQ; i++) {
            u128 q = QV[i]; u64 c3 = icbrt(q);
            size_t nd = divisors(QB[i], QE_[i], 2 * (u128)c3 + 2, D, dcap);
            for (size_t t = 0; t < nd; t++) {
                u128 d = D[t];
                if (d >= c3 && d * d * d >= q && d * d * d <= 4 * q) {         // case 1
                    u128 s = q / d;
                    if (d * d >= s && (d * d - s) % 3 == 0) {
                        u128 ab = (d * d - s) / 3;
                        if (d * d >= 4 * ab) {
                            u128 disc = d * d - 4 * ab, r = isqrt128(disc);
                            if (r * r == disc && (d + r) % 2 == 0 && d > r) {
                                u128 A = (d - r) / 2, B = (d + r) / 2;
                                if (A >= 1 && A * A * A + B * B * B == q) report(A * A * A, B * B * B, q, 1);
                            }
                        }
                    }
                }
                if (d <= c3 && d * d * d < q) {                                // case 3b
                    u128 s = q / d;
                    if (12 * s >= 3 * d * d) {
                        u128 disc = 12 * s - 3 * d * d, r = isqrt128(disc);
                        if (r * r == disc && r > 3 * d && (r - 3 * d) % 6 == 0) {
                            u128 P = (r - 3 * d) / 6, C = P + d;
                            if (P >= 1 && C * C * C - P * P * P == q && C * C * C <= N) report(q, P * P * P, C * C * C, 4);
                        }
                    }
                }
            }
        }
        free(D);
    }
    fprintf(stderr, "divisor cases done (%.1fs)\n", omp_get_wtime() - t0);
    // case 2, part o in S7 (prime exponent >= 7): c = q1 + s in Q
    #pragma omp parallel for schedule(dynamic, 256)
    for (long long i = 0; i < (long long)nQ; i++) {
        u128 q1 = QV[i];
        for (size_t t = 0; t < nS7; t++) { u128 c = q1 + S7[t]; if (c > N) break; if (in_Q(c)) report(q1, S7[t], c, 2); }
    }
    fprintf(stderr, "S7 part done (%.1fs)\n", omp_get_wtime() - t0);
    #pragma omp parallel for schedule(dynamic, 32)
    for (long long i = 0; i < (long long)nQ; i++) {
        u128 q1 = QV[i];
        int Av_[NMOD], Mv_[NMOD], LO_[3][NMOD], HI_[3][NMOD], U_[3][NMOD];
        for (int k = 0; k < NMOD; k++) {
            Av_[k] = RS[k][i]; Mv_[k] = (int)MODS[k];
            for (int ty = 0; ty < 3; ty++) { LO_[ty][k] = (int)(u32)MASK[ty][k]; HI_[ty][k] = (int)(u32)(MASK[ty][k] >> 32); U_[ty][k] = MASK[ty][k] != ~0ULL; }
        }
        #define Av(k) _mm256_set1_epi32(Av_[k])
        #define Mv(k) _mm256_set1_epi32(Mv_[k])
        const __m256i Z = _mm256_setzero_si256(), ONE = _mm256_set1_epi32(1), K32 = _mm256_set1_epi32(32);
        #define LD(k, j) _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)(RS[k] + (j))))
        #define TEST(ty, k, d) _mm256_and_si256(_mm256_or_si256(_mm256_srlv_epi32(_mm256_set1_epi32(LO_[ty][k]), d), _mm256_srlv_epi32(_mm256_set1_epi32(HI_[ty][k]), _mm256_sub_epi32(d, K32))), ONE)
        // ---- case 2, o = c - q1 a cube / 4th power / 5th power
        size_t j = i + 1;
        for (; j + 8 <= nQ; j += 8) {
            __m256i c3 = ONE, c4 = ONE, c5 = ONE;
            for (int k = 0; k < NMOD; k++) {
                __m256i d = _mm256_sub_epi32(LD(k, j), Av(k));
                d = _mm256_add_epi32(d, _mm256_and_si256(_mm256_cmpgt_epi32(Z, d), Mv(k)));
                if (U_[0][k]) c3 = _mm256_and_si256(c3, TEST(0, k, d)); if (U_[1][k]) c4 = _mm256_and_si256(c4, TEST(1, k, d)); if (U_[2][k]) c5 = _mm256_and_si256(c5, TEST(2, k, d));
            }
            __m256i any = _mm256_or_si256(c3, _mm256_or_si256(c4, c5));
            int mask = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(any, ONE)));
            while (mask) {
                int l = __builtin_ctz(mask); mask &= mask - 1;
                u128 o = QV[j + l] - q1;
                if (is_cube(o) || is_pow(o, 4) || is_pow(o, 5)) report(q1, o, QV[j + l], 2);
            }
        }
        for (; j < nQ; j++) { u128 o = QV[j] - q1; if (is_cube(o) || is_pow(o, 4) || is_pow(o, 5)) report(q1, o, QV[j], 2); }
        // ---- case 3a, s = q1 + q2 a cube, q2 >= q1, s <= N
        size_t jmax; { u128 lim = N - q1; size_t L = i, R = nQ; while (L < R) { size_t M = (L + R) / 2; if (QV[M] <= lim) L = M + 1; else R = M; } jmax = L; }
        j = i;
        for (; j + 8 <= jmax; j += 8) {
            __m256i c3 = ONE;
            for (int k = 0; k < NMOD; k++) {
                if (MASK[0][k] == ~0ULL) continue;
                __m256i d = _mm256_add_epi32(LD(k, j), Av(k));
                d = _mm256_sub_epi32(d, _mm256_and_si256(_mm256_cmpgt_epi32(d, _mm256_sub_epi32(Mv(k), ONE)), Mv(k)));
                c3 = _mm256_and_si256(c3, TEST(0, k, d));
            }
            int mask = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(c3, ONE)));
            while (mask) { int l = __builtin_ctz(mask); mask &= mask - 1; u128 sm = q1 + QV[j + l]; if (is_cube(sm)) report(q1, QV[j + l], sm, 3); }
        }
        for (; j < jmax; j++) { u128 sm = q1 + QV[j]; if (is_cube(sm)) report(q1, QV[j], sm, 3); }
        #undef LD
        #undef TEST
        #undef Av
        #undef Mv
    }
    fclose(out);
    printf("N=10^%d |Q|=%zu solutions(incl. duplicates across cases)=%llu [c1 %llu, c2 %llu, c3a %llu, c3b %llu] COPRIME=%llu time=%.1fs\n",
           E, nQ, nsol, cnt[0], cnt[1], cnt[2], cnt[3], ncop, omp_get_wtime() - t0);
    return ncop ? 1 : 0;
}
