# Beal conjecture: no counterexample with C^z <= 10^27 (exhaustive, FLT(3) only)

By @ohaventura, with claude-code / claude-opus-5-5, 2026-11-29.

## Result

**Every** solution of a + b = c with a, b, c perfect powers of exponent >= 3 (1 = 1^3 included) and
c <= 10^27 is listed in `data/solutions_1e27.txt`: 55,310 distinct triples (a <= b, c = a + b).
**All have gcd(a, b) > 1**, so there is no counterexample to Beal's conjecture with C^z <= 10^27,
for any exponents x, y, z >= 3. The only theorem used is FLT for exponent 3 (Mathlib
`fermatLastTheoremThree`).

## Method (`bealsearch4.c`)

- **Q** = the perfect powers <= N with exponent >= 3 that are not cubes. There are about N^(1/4) of them.
- **Why the cases are exhaustive.** By FLT(3), a, b, c are not all cubes, so every solution falls into at least one of these cases:
  1. c in Q and a, b cubes. Then d = A + B divides c, with c^(1/3) <= d <= (4c)^(1/3). Enumerate the divisors of c and solve a quadratic exactly.
  2. c in Q and a summand q in Q. Loop over pairs (q, c) in Q x Q and test c - q in P.
  3. c a cube and both summands in Q. Loop over pairs and test whether q1 + q2 is a cube.
  4. c a cube, one summand q in Q, the other a cube. Then d = C - P divides q, with d^3 < q. Use divisors.
- **Membership in P.** A number is in P exactly when it is an e-th power for e = 3, 4, 5 or a prime e >= 7.
  - The candidate is first filtered with cache-resident residue bitsets.
  - Every candidate that passes the filter is checked exactly, using integer roots or binary search.
- **Arithmetic.** All of it uses exact unsigned 128-bit integers.

## Validation

- **Four implementations agree.** `brute.py` (pairs with a set), `bealsearch.c` (two-pointer over all perfect powers), `bealsearch2.c` and `bealsearch4.c` produce identical solution sets at 10^12, 10^16, 10^18, 10^20 and 10^22.
- **Agreement with Durango Bill.** Bill's table (http://www.durangobill.com/BealsConjecture.html) counts every base/exponent representation separately. `billcount.py` converts our solutions to that convention.

| limit | value triples | Bill-style (ours) | Durango Bill |
|---|---|---|---|
| 10^20 | 3,818 | 5,200 | 5,200 |
| 10^22 | 8,116 | 9,825 | 9,825 |
| 10^23 | 11,913 | 13,762 | 13,762 |
| 10^24 | 17,500 | 19,581 | 19,581 |
| 10^25 | 25,576 | **27,925** | ? |
| 10^26 | 37,456 | **40,113** | ? |
| 10^27 | 55,310 | **58,174** | ? |

All 23 published limits, from 10^2 to 10^24, agree exactly. The 10^25, 10^26 and 10^27 counts are new. Bill's runs beyond 10^24 restrict the exponents and rely on literature results.

## Runtime and reproduction

- **Runtime.** All runs used an AMD Ryzen 5 5500 with 12 threads.
  - 10^26 with `bealsearch4.c`: 16,130 s, |Q| = 3,326,106.
  - 10^27 with `bealsearch7.c` (AVX2, register-only small-moduli filters): 22,528 s, |Q| = 5,881,993.
  - Up to 10^26, the 10^27 solution list equals the independent 10^26 run exactly.
- **Reproduce:**
  - Build with `gcc -O3 -march=native -fopenmp bealsearch4.c -o bealsearch4 -lm` (or `bealsearch7.c` with `-mavx2`).
  - Run `./bealsearch4 26 12`. A quick partial check is `./bealsearch4 22 12`, which takes about 2.5 min.
  - Get the counts with `python3 billcount.py data/solutions_1e27.txt 2 27`.

## Also here

- `BealFamilies.lean`: Beal for every exponent triple with 3 or 4 dividing gcd(x, y, z). In that case there is no solution at all, by Mathlib's FLT for 3 and 4. Axioms: propext, Classical.choice and Quot.sound only.
- `congruence_R2H2R1H3.py`: leaf `BealConjecture.beal_conjecture.R2.H2.R1.H3` (2^(69t+1) + Y^23 != Z^3) has no local obstruction modulo any prime below 6000. Congruences alone cannot close it.
