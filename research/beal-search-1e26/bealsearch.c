// Exhaustive search for solutions of a + b = c with a, b, c perfect powers with exponent >= 3
// (a = A^x, b = B^y, c = C^z, x,y,z >= 3), all <= N. Reports every solution; a solution with
// gcd(a, b) = 1 would be a counterexample to Beal's conjecture.
//
// Completeness: by Fermat's Last Theorem for exponent 3 (Euler; Mathlib `fermatLastTheoremThree`),
// a, b, c cannot all be perfect cubes. So at least one of them lies in Q = P \ Cubes:
//   case (i)  c in Q: two-pointer search over sorted P for a + b = c, a <= b;
//   case (ii) c a cube and one summand q in Q: for each q, two-pointer over (Cubes, P) for c - p = q.
// Usage: bealsearch N_exponent threads   (N = 10^N_exponent, at most 10^36)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>
typedef unsigned __int128 u128;
typedef unsigned long long u64;

static int cmp128(const void *x, const void *y) { u128 a = *(const u128 *)x, b = *(const u128 *)y; return a < b ? -1 : a > b; }
static void pr(char *s, u128 x) { char t[48]; int i = 0; if (!x) { strcpy(s, "0"); return; } while (x) { t[i++] = '0' + (int)(x % 10); x /= 10; } for (int j = 0; j < i; j++) s[j] = t[i - 1 - j]; s[i] = 0; }
static u128 gcd128(u128 a, u128 b) { while (b) { u128 r = a % b; a = b; b = r; } return a; }
static int is_cube(u128 v) {
    u64 r = (u64)cbrtl((long double)v); if (r > 2) r -= 2; else r = 0;
    while ((u128)(r + 1) * (r + 1) * (r + 1) <= v) r++;
    return (u128)r * r * r == v;
}

static u128 *P, *Cu, *Q; static size_t nP, nC, nQ;
static u64 nsol = 0, ncop = 0, nsol_i = 0, nsol_ii = 0;
static FILE *out;

static void report(u128 a, u128 b, u128 c, int cs) {
    if (a > b) { u128 t = a; a = b; b = t; }
    int cop = gcd128(a, b) == 1;
    char sa[48], sb[48], sc[48]; pr(sa, a); pr(sb, b); pr(sc, c);
    #pragma omp critical
    {
        nsol++; if (cs == 1) nsol_i++; else nsol_ii++;
        if (cop) { ncop++; printf("*** COPRIME SOLUTION (case %d): %s + %s = %s\n", cs, sa, sb, sc); }
        fprintf(out, "%d %s %s %s %s\n", cs, cop ? "COPRIME" : "shared", sa, sb, sc);
    }
}

int main(int argc, char **argv) {
    int E = atoi(argv[1]); omp_set_num_threads(atoi(argv[2]));
    u128 N = 1; for (int i = 0; i < E; i++) N *= 10;
    double t0 = omp_get_wtime();
    // generate all perfect powers with exponent >= 3 up to N, including 1
    size_t cap = 1 << 20; P = malloc(cap * sizeof(u128)); nP = 0;
    P[nP++] = 1;
    for (int e = 3; e < 128; e++) {
        if (((u128)1 << e) > N) break;
        for (u64 b = 2; ; b++) {
            u128 v = 1; int over = 0;
            for (int k = 0; k < e; k++) { if (v > N / b) { over = 1; break; } v *= b; }
            if (over || v > N) break;
            if (nP == cap) { cap *= 2; P = realloc(P, cap * sizeof(u128)); }
            P[nP++] = v;
        }
    }
    qsort(P, nP, sizeof(u128), cmp128);
    size_t w = 0; for (size_t i = 0; i < nP; i++) if (!w || P[i] != P[w - 1]) P[w++] = P[i];
    nP = w;
    Cu = malloc(nP * sizeof(u128)); Q = malloc(nP * sizeof(u128)); nC = nQ = 0;
    for (size_t i = 0; i < nP; i++) { if (is_cube(P[i])) Cu[nC++] = P[i]; else Q[nQ++] = P[i]; }
    fprintf(stderr, "N=10^%d |P|=%zu |Cubes|=%zu |Q|=%zu (%.1fs)\n", E, nP, nC, nQ, omp_get_wtime() - t0);
    char fn[64]; sprintf(fn, "solutions_1e%d.txt", E); out = fopen(fn, "w");

    // case (i): c in Q
    #pragma omp parallel for schedule(dynamic, 16)
    for (long long qi = 0; qi < (long long)nQ; qi++) {
        u128 c = Q[qi];
        // hi = last index with P[hi] < c
        size_t lo = 0, hi; { size_t L = 0, R = nP; while (L < R) { size_t M = (L + R) / 2; if (P[M] < c) L = M + 1; else R = M; } if (L == 0) continue; hi = L - 1; }
        while (lo <= hi) {
            u128 s = P[lo] + P[hi];
            if (s == c) { report(P[lo], P[hi], c, 1); lo++; if (hi == 0) break; hi--; }
            else if (s < c) lo++;
            else { if (hi == 0) break; hi--; }
        }
    }
    double t1 = omp_get_wtime();
    fprintf(stderr, "case (i) done (%.1fs)\n", t1 - t0);
    // case (ii): c a cube, q in Q a summand, p = c - q in P (p >= 1)
    #pragma omp parallel for schedule(dynamic, 16)
    for (long long qi = 0; qi < (long long)nQ; qi++) {
        u128 q = Q[qi];
        size_t pj = 0;
        size_t ci; { size_t L = 0, R = nC; while (L < R) { size_t M = (L + R) / 2; if (Cu[M] <= q) L = M + 1; else R = M; } ci = L; }
        for (; ci < nC; ci++) {
            u128 c = Cu[ci], target = c - q;      // need p = target in P
            while (pj < nP && P[pj] < target) pj++;
            if (pj == nP) break;
            if (P[pj] == target) report(q, target, c, 2);
        }
    }
    fclose(out);
    printf("N=10^%d |P|=%zu |Q|=%zu solutions(found, incl. duplicates across cases)=%llu [case i %llu, case ii %llu] COPRIME=%llu time=%.1fs\n",
           E, nP, nQ, nsol, nsol_i, nsol_ii, ncop, omp_get_wtime() - t0);
    return ncop ? 1 : 0;
}
