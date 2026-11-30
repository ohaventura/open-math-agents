// Search for leaf BealConjecture.beal_conjecture.R2.H3:  a^x + b^y = 2^k,  a, b odd,  x, y >= 3,
// k >= 3 (H3 also asks gcd(x, y) = 1; we drop that, so this searches a superset), for all k <= K.
// Any solution would be a Beal counterexample (odd a, b with a sum 2^k are coprime).
//
// Completeness. Write each term with its largest exponent ("degree").
//  * Both degrees divisible by 3 means a'^3 + b'^3 = 2^k: (a'+b') * (a'^2 - a'b' + b'^2) = 2^k, and the
//    second factor is odd, so it is 1, so a' = b' = 1 and 2^k = 2 < 8. No solution (elementary).
//  * Otherwise some term T1 has an exponent not divisible by 3 and >= 4, so it is a 4th power, a 5th
//    power, or a p-th power for a prime p >= 7 (an exponent >= 4 with no factor 3 is divisible by 4
//    or by a prime >= 5). The other term T2 = 2^k - T1 is a cube, 4th, 5th or prime-p'-th power, p' >= 7.
//      A: T1 in {a^4, a^5}, test T2 cube / 4th / 5th power;
//      B: T1 = a^p, p >= 7 prime, test T2 cube / 4th / 5th / p'-th power (p' >= 7 prime).
//    (A pair with T1 of type 4 or 5 and T2 of prime type >= 7 is found in B with the roles swapped.)
// Tests are residue filters only (cheap, any size of 2^k): a value can be an e-th power only if its
// residue mod m is an e-th power residue, for every m. For p' >= 7, primes q = 1 mod p' and Euler's
// criterion. Every survivor (a, e, k) is written out and re-checked EXACTLY by h3verify.py, so filters
// can only cost time, never lose solutions.
// Mode odd=1: a odd (the H3 search). odd=0: all a >= 1 (control: the output must contain every
// c = 2^k solution of the main Beal search that is not cube+cube).
// Usage: h3search K odd threads survivors_file
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
typedef unsigned long long u64;

static const int MODS[] = {61, 37, 13, 41, 31, 181, 151, 211, 97, 73, 109, 157, 101, 16, 9, 25, 7, 11, 5, 17, 19,
                           29, 43, 53, 67, 71, 79, 89, 103, 113, 127, 131, 137, 139, 149, 163, 191, 193, 199, 223,
                           229, 241, 251, 271, 281};
#define NM ((int)(sizeof(MODS) / sizeof(MODS[0])))
static unsigned char TAB[NM][512];        // bit0: cube residue, bit1: 4th power residue, bit2: 5th power residue
static int K, ODD;
static unsigned short P2[200][NM];        // 2^k mod m
// prime exponents p' >= 7 for T2 in case B: NQ primes q = 1 mod p'
#define NQ 4
static int NPP, PP[64]; static u64 QQ[64][NQ]; static u64 Q2[64][NQ][200];
static FILE *out; static u64 nsurv = 0;

static u64 pw(u64 b, u64 e, u64 m) { u64 r = 1 % m; b %= m; while (e) { if (e & 1) r = r * b % m; b = b * b % m; e >>= 1; } return r; }
static int isprime(u64 n) { if (n < 2) return 0; for (u64 d = 2; d * d <= n; d++) if (n % d == 0) return 0; return 1; }
static int bitlen(u64 a) { int l = 0; while (a) { l++; a >>= 1; } return l; }
static void survivor(u64 a, int e, int k, int mask) {
    #pragma omp critical
    { nsurv++; fprintf(out, "%llu %d %d %d\n", a, e, k, mask); }
}

// residues r[mi] of T1 = a^e; test T2 = 2^k - T1 for every k with 2^k possibly > T1.
static void run_T1(u64 a, int e, int withP) {
    unsigned short r[NM]; u64 rq[64][NQ];
    for (int i = 0; i < NM; i++) r[i] = (unsigned short)pw(a, e, MODS[i]);
    if (withP) for (int j = 0; j < NPP; j++) for (int t = 0; t < NQ; t++) rq[j][t] = pw(a, e, QQ[j][t]);
    int k0 = e * (bitlen(a) - 1) + 1; if (k0 < 3) k0 = 3;          // 2^k <= a^e for k < k0
    for (int k = k0; k <= K; k++) {
        int mask = 7;
        for (int i = 0; i < NM && mask; i++) { int m = MODS[i], v = P2[k][i] - r[i]; if (v < 0) v += m; mask &= TAB[i][v]; }
        if (mask) { survivor(a, e, k, mask); continue; }
        if (!withP) continue;
        for (int j = 0; j < NPP; j++) {                            // T2 a p'-th power?
            int ok = 1;
            for (int t = 0; t < NQ && ok; t++) { u64 q = QQ[j][t], v = (Q2[j][t][k] + q - rq[j][t]) % q; if (v && pw(v, (q - 1) / PP[j], q) != 1) ok = 0; }
            if (ok) { survivor(a, e, k, 8 + j); break; }
        }
    }
}

int main(int argc, char **argv) {
    K = atoi(argv[1]); ODD = atoi(argv[2]); omp_set_num_threads(atoi(argv[3])); out = fopen(argv[4], "w");
    if (K > 199) { fprintf(stderr, "K <= 199\n"); return 2; }
    double t0 = omp_get_wtime();
    for (int i = 0; i < NM; i++) { int m = MODS[i];
        for (int t = 0; t < m; t++) { TAB[i][pw(t, 3, m)] |= 1; TAB[i][pw(t, 4, m)] |= 2; TAB[i][pw(t, 5, m)] |= 4; }
        for (int k = 0; k <= K; k++) P2[k][i] = (unsigned short)pw(2, k, m); }
    for (int p = 7; p <= K; p++) if (isprime(p)) {               // 3^p < 2^K needed for an odd base >= 3
        PP[NPP] = p; int t = 0;
        for (u64 q = 2 * p + 1; t < NQ; q += 2 * p) if (isprime(q)) { QQ[NPP][t] = q; for (int k = 0; k <= K; k++) Q2[NPP][t][k] = pw(2, k, q); t++; }
        NPP++;
    }
    // case A: T1 = a^4 (a^4 < 2^K) and a^5
    u64 amax = 1; while (bitlen(amax + 1) * 4 - 4 < K) amax = amax * 2 + 1;   // generous; k0 > K skips the rest
    u64 step = ODD ? 2 : 1;
    #pragma omp parallel for schedule(dynamic, 1024)
    for (long long i = 0; i < (long long)(amax / step + 1); i++) {
        u64 a = 1 + i * step;
        run_T1(a, 4, 0);
        if (5 * (bitlen(a) - 1) + 1 <= K) run_T1(a, 5, 0);
    }
    double tA = omp_get_wtime() - t0;
    // case B: T1 = a^p, p >= 7 prime
    for (int p = 7; p <= K; p++) if (isprime(p)) {
        u64 bmax = 1; while ((u64)p * (bitlen(bmax + 1) - 1) + 1 <= (u64)K) bmax++;
        #pragma omp parallel for schedule(dynamic, 256)
        for (long long i = 0; i < (long long)(bmax / step + 1); i++) { u64 a = 1 + i * step; if (a <= bmax) run_T1(a, p, 1); }
    }
    fclose(out);
    printf("K=%d odd=%d survivors=%llu  caseA %.1fs  total %.1fs\n", K, ODD, nsurv, tA, omp_get_wtime() - t0);
    return 0;
}
