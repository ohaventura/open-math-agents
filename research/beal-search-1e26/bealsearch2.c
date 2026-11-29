// Version 2 of the exhaustive Beal search: all a + b = c with a, b, c perfect powers of exponent
// >= 3 (1 included as 1^3), c <= N, N = 10^E (E <= 36). Cubes are never stored.
// Let Q = perfect powers <= N with exponent >= 3 that are NOT perfect cubes. By FLT for exponent 3,
// not all of a, b, c are cubes, so each solution (a <= b) falls in at least one case:
//   1. c in Q, a, b cubes:      A^3 + B^3 = c; d = A+B | c, c^(1/3) <= d <= (4c)^(1/3).
//   2. c in Q, a or b in Q:     loop q1 in Q, c in Q, q1 < c; test c - q1 in P.
//   3a. c cube, a, b in Q:      loop q1 <= q2 in Q; test q1 + q2 a cube (<= N).
//   3b. c cube, one summand q in Q, the other a cube: C^3 - P^3 = q; d = C-P | q, d^3 < q.
// Membership in P: exact cube test, or binary search in Q.
// Usage: bealsearch2 E threads
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>
typedef unsigned __int128 u128;
typedef unsigned long long u64;

static u128 N;
typedef struct { u128 v; u64 base; int exp; } QE;
static QE *Qv; static size_t nQ;
static u64 nsol = 0, ncop = 0, cnt[4] = {0};
static FILE *out;

static int cmpq(const void *x, const void *y) { u128 a = ((const QE *)x)->v, b = ((const QE *)y)->v; return a < b ? -1 : a > b; }
static void pr(char *s, u128 x) { char t[48]; int i = 0; if (!x) { strcpy(s, "0"); return; } while (x) { t[i++] = '0' + (int)(x % 10); x /= 10; } for (int j = 0; j < i; j++) s[j] = t[i - 1 - j]; s[i] = 0; }
static u128 gcd128(u128 a, u128 b) { while (b) { u128 r = a % b; a = b; b = r; } return a; }
static u64 icbrt(u128 v) { u64 r = (u64)cbrtl((long double)v); if (r > 2) r -= 2; else r = 0; while ((u128)(r + 1) * (r + 1) * (r + 1) <= v) r++; while (r && (u128)r * r * r > v) r--; return r; }
static int is_cube(u128 v) { u64 r = icbrt(v); return (u128)r * r * r == v; }
static u128 isqrt128(u128 v) { u128 r = (u128)sqrtl((long double)v); if (r > 2) r -= 2; else r = 0; while ((r + 1) * (r + 1) <= v) r++; while (r && r * r > v) r--; return r; }
static int in_Q(u128 v) { size_t L = 0, R = nQ; while (L < R) { size_t M = (L + R) / 2; if (Qv[M].v < v) L = M + 1; else R = M; } return L < nQ && Qv[L].v == v; }
static unsigned char CR[819];           // cube residues mod 819 = 7*9*13
static u64 *QB; static const int QBITS = 28;  // bitset filter of Q values
static inline u64 qh(u128 v) { u64 x = (u64)v ^ (u64)(v >> 64) * 0x9E3779B97F4A7C15ULL; x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ULL; return x >> (64 - QBITS); }
static inline int maybe_cube(u128 v) { u64 hi = (u64)(v >> 64), lo = (u64)v; /* 2^64 mod 819 = 16 */ return CR[(unsigned)(((hi % 819) * 16 + lo % 819) % 819)]; }
static inline int maybe_Q(u128 v) { u64 h = qh(v); return (QB[h >> 6] >> (h & 63)) & 1; }
static int in_P(u128 v) { return v >= 1 && ((maybe_cube(v) && is_cube(v)) || (maybe_Q(v) && in_Q(v))); }

static void report(u128 a, u128 b, u128 c, int cs) {
    if (a > b) { u128 t = a; a = b; b = t; }
    int cop = gcd128(a, b) == 1;
    char sa[48], sb[48], sc[48]; pr(sa, a); pr(sb, b); pr(sc, c);
    #pragma omp critical
    {
        nsol++; cnt[cs - 1 > 3 ? 3 : cs - 1]++;
        if (cop) { ncop++; printf("*** COPRIME SOLUTION (case %d): %s + %s = %s\n", cs, sa, sb, sc); fflush(stdout); }
        fprintf(out, "%d %s %s %s %s\n", cs, cop ? "COPRIME" : "shared", sa, sb, sc);
    }
}

// divisors of base^exp
static int factor(u64 n, u64 *pr_, int *ex) { int k = 0; for (u64 p = 2; p * p <= n; p++) if (n % p == 0) { pr_[k] = p; ex[k] = 0; while (n % p == 0) { n /= p; ex[k]++; } k++; } if (n > 1) { pr_[k] = n; ex[k++] = 1; } return k; }
static size_t divisors(u64 base, int exp, u128 *D, size_t cap) {
    u64 p[32]; int e[32]; int k = factor(base, p, e);
    size_t n = 1; D[0] = 1;
    for (int i = 0; i < k; i++) {
        size_t cur = n; u128 pw = 1;
        for (int j = 1; j <= e[i] * exp; j++) {
            pw *= p[i];
            for (size_t t = 0; t < cur; t++) { if (n >= cap) { fprintf(stderr, "divisor cap\n"); exit(3); } D[n++] = D[t] * pw; }
        }
    }
    return n;
}

int main(int argc, char **argv) {
    int E = atoi(argv[1]); omp_set_num_threads(atoi(argv[2]));
    N = 1; for (int i = 0; i < E; i++) N *= 10;
    double t0 = omp_get_wtime();
    size_t cap = 1 << 16; Qv = malloc(cap * sizeof(QE)); nQ = 0;
    for (int e = 4; e < 128; e++) {              // exponent-3 powers are cubes; Q needs exponent >= 4 forms
        if (((u128)1 << e) > N) break;
        for (u64 b = 2; ; b++) {
            u128 v = 1; int over = 0;
            for (int k = 0; k < e; k++) { if (v > N / b) { over = 1; break; } v *= b; }
            if (over || v > N) break;
            if (is_cube(v)) continue;
            if (nQ == cap) { cap *= 2; Qv = realloc(Qv, cap * sizeof(QE)); }
            Qv[nQ].v = v; Qv[nQ].base = b; Qv[nQ].exp = e; nQ++;
        }
    }
    qsort(Qv, nQ, sizeof(QE), cmpq);
    size_t w = 0; for (size_t i = 0; i < nQ; i++) if (!w || Qv[i].v != Qv[w - 1].v) Qv[w++] = Qv[i];
    nQ = w;
    for (int r = 0; r < 819; r++) CR[(r * r % 819) * r % 819] = 1;
    QB = calloc((1ULL << QBITS) / 64, 8);
    for (size_t i = 0; i < nQ; i++) { u64 h = qh(Qv[i].v); QB[h >> 6] |= 1ULL << (h & 63); }
    fprintf(stderr, "N=10^%d |Q|=%zu (%.1fs)\n", E, nQ, omp_get_wtime() - t0);
    char fn[64]; sprintf(fn, "solutions2_1e%d.txt", E); out = fopen(fn, "w");

    // cases 1 and 3b: divisor methods, per q in Q
    #pragma omp parallel
    {
        size_t dcap = 1 << 22; u128 *D = malloc(dcap * sizeof(u128));
        #pragma omp for schedule(dynamic, 64)
        for (long long i = 0; i < (long long)nQ; i++) {
            u128 q = Qv[i].v;
            size_t nd = divisors(Qv[i].base, Qv[i].exp, D, dcap);
            u64 c3 = icbrt(q);                       // floor(q^(1/3))
            for (size_t t = 0; t < nd; t++) {
                u128 d = D[t];
                // case 1: A^3 + B^3 = q with A + B = d, d^3 >= q, d^3 <= 4q
                if (d >= c3 && d <= 2 * (u128)c3 + 2 && d * d * d >= q && d * d * d <= 4 * q) {
                    u128 s = q / d;                    // A^2 - AB + B^2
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
                // case 3b: C^3 - P^3 = q with C - P = d, d^3 < q
                if (d <= c3 && d * d * d < q) {
                    u128 s = q / d;                    // C^2 + CP + P^2 = 3P^2 + 3dP + d^2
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
    // cases 2 and 3a: pairs in Q x Q
    #pragma omp parallel for schedule(dynamic, 64)
    for (long long i = 0; i < (long long)nQ; i++) {
        u128 q1 = Qv[i].v;
        for (size_t j = i + 1; j < nQ; j++) {            // case 2: c = Qv[j] > q1, other = c - q1
            u128 c = Qv[j].v, o = c - q1;
            if (in_P(o)) report(q1, o, c, 2);
        }
        for (size_t j = i; j < nQ; j++) {                // case 3a: q1 + q2 cube <= N
            u128 s = q1 + Qv[j].v;
            if (s > N) break;
            if (maybe_cube(s) && is_cube(s)) report(q1, Qv[j].v, s, 3);
        }
    }
    fclose(out);
    printf("N=10^%d |Q|=%zu solutions(incl. duplicates across cases)=%llu [c1 %llu, c2 %llu, c3a %llu, c3b %llu] COPRIME=%llu time=%.1fs\n",
           E, nQ, nsol, cnt[0], cnt[1], cnt[2], cnt[3], ncop, omp_get_wtime() - t0);
    return ncop ? 1 : 0;
}
