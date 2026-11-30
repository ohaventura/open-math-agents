// Independent check of the class the main search skips by assuming FLT(3): solutions with x, y, z
// all divisible by 3 are exactly the solutions of A^3 + B^3 = C^3 (absorb the cofactors into the
// bases). This searches A^3 + B^3 = m*C^3 for all C <= M, assuming nothing.
//   d = A + B divides m*C^3, and (since (A+B)^3/4 <= A^3+B^3 < (A+B)^3) m*C^3 < d^3 <= 4*m*C^3.
//   For each such divisor d: A^2 - AB + B^2 = s = m*C^3/d, AB = (d^2 - s)/3, A, B roots of
//   t^2 - d t + AB. Every candidate is re-checked exactly (unsigned 128-bit).
// m = 1 is the real check; m = 2 is a positive control (A = B = C is always a solution, so it
// must report exactly M solutions, and nothing more since A^3 + B^3 = 2C^3 has only A = B).
// Usage: cubecheck M m threads
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <omp.h>
typedef unsigned __int128 u128;
typedef unsigned long long u64;
static unsigned *spf;
static u128 isqrt128(u128 v) { u128 r = (u128)sqrtl((long double)v); if (r > 2) r -= 2; else r = 0; while ((r + 1) * (r + 1) <= v) r++; while (r && r * r > v) r--; return r; }

int main(int argc, char **argv) {
    u64 M = strtoull(argv[1], 0, 10), m = strtoull(argv[2], 0, 10); omp_set_num_threads(atoi(argv[3]));
    double t0 = omp_get_wtime();
    spf = calloc(M + 1, sizeof(unsigned));
    for (u64 i = 2; i <= M; i++) if (!spf[i]) for (u64 j = i; j <= M; j += i) if (!spf[j]) spf[j] = (unsigned)i;
    u64 nsol = 0, ntriv = 0;
    #pragma omp parallel reduction(+:nsol, ntriv)
    {
        u128 *D = malloc(sizeof(u128) * (1 << 22));
        #pragma omp for schedule(dynamic, 4096)
        for (u64 C = 1; C <= M; C++) {
            u64 p[40]; int e[40], k = 0, mm = (int)m;
            // factor m * C^3: C via spf, m by trial division (m is tiny)
            for (u64 c = C; c > 1;) { u64 q = spf[c]; int t = 0; while (c % q == 0) { c /= q; t++; } p[k] = q; e[k++] = 3 * t; }
            for (int q = 2; mm > 1; q++) while (mm % q == 0) { mm /= q; int f = 0; for (int i = 0; i < k; i++) if (p[i] == (u64)q) { e[i]++; f = 1; } if (!f) { p[k] = q; e[k++] = 1; } }
            u128 V = (u128)m * C * C * C;
            size_t n = 1; D[0] = 1;
            for (int i = 0; i < k; i++) { size_t cur = n; u128 pw = 1; for (int j = 1; j <= e[i]; j++) { pw *= p[i]; for (size_t t = 0; t < cur; t++) D[n++] = D[t] * pw; } }
            for (size_t t = 0; t < n; t++) {
                u128 d = D[t];
                if (d * d * d <= V || d * d * d > 4 * V) continue;
                u128 s = V / d;
                if (d * d < s || (d * d - s) % 3) continue;
                u128 ab = (d * d - s) / 3;
                if (d * d < 4 * ab) continue;
                u128 disc = d * d - 4 * ab, r = isqrt128(disc);
                if (r * r != disc || (d + r) % 2 || r >= d) continue;
                u128 A = (d - r) / 2, B = (d + r) / 2;
                if (A < 1 || A * A * A + B * B * B != V) continue;
                if (A == B) ntriv++; else { nsol++; printf("SOLUTION %llu^3 + %llu^3 = %llu * %llu^3\n", (u64)A, (u64)B, m, C); }
            }
        }
        free(D);
    }
    printf("M=%llu m=%llu: nontrivial=%llu  A=B solutions=%llu  time=%.1fs\n", M, m, nsol, ntriv, omp_get_wtime() - t0);
    return 0;
}
