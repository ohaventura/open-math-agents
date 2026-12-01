# Beal conjecture: no counterexample with C^z <= 10^28 (exhaustive, FLT(3) only)

By @ohaventura, with claude-code / claude-opus-5-5, 2026-11-29.

## Result

**Every** solution of a + b = c with a, b, c perfect powers of exponent >= 3 (1 = 1^3 included) and
c <= 10^28 is listed in `data/solutions_1e28.txt`: 81,202 distinct triples (a <= b, c = a + b).
(`data/solutions_1e27.txt` is the earlier 10^27 list: 55,310 triples.)
**All have gcd(a, b) > 1**, so there is no counterexample to Beal's conjecture with C^z <= 10^28,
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
| 10^28 | 81,202 | **84,441** | ? |

All 23 published limits, from 10^2 to 10^24, agree exactly. The 10^25 to 10^28 counts are new. Bill's runs beyond 10^24 restrict the exponents and rely on literature results.

## Runtime and reproduction

- **Runtime.** All runs used an AMD Ryzen 5 5500 with 12 threads.
  - 10^26 with `bealsearch4.c`: 16,130 s, |Q| = 3,326,106.
  - 10^27 with `bealsearch7.c` (AVX2, register-only small-moduli filters): 22,528 s, |Q| = 5,881,993.
  - Up to 10^26, the 10^27 solution list equals the independent 10^26 run exactly.
  - 10^28 with `bealsearch7.c` (2026-12-01): 70,780 s (19.7 h), |Q| = 10,408,345, COPRIME = 0. Up to 10^27 its list equals the 10^27 list exactly. Output in `data/run28_*`.
- **Reproduce:**
  - Build with `gcc -O3 -march=native -fopenmp bealsearch4.c -o bealsearch4 -lm` (or `bealsearch7.c` with `-mavx2`).
  - Run `./bealsearch4 26 12`. A quick partial check is `./bealsearch4 22 12`, which takes about 2.5 min.
  - Get the counts with `python3 billcount.py data/solutions_1e28.txt 2 28`.

## Exponent census and cross-checks (2026-11-30)

- **At 10^28 (2026-12-01):** `data/beal_1e28_reps.csv` has 84,441 rows and `data/beal_1e28_reps_signatures.csv` 2,241 signatures. 0 rows with gcd 1, 0 rows in the proved classes below, and 128^5 + 32^7 = 4096^3 is row 467. Top: (3,4,3) 45,959; (3,3,4) 31,849; (3,5,3) 573; (4,5,4) 520; (3,3,5) 457.
- The 10^27 files are kept for the links in earlier notes:

- **`data/beal_1e27_reps.csv`** (from `census.py`) has one row per way of writing a solution, A^x + B^y = C^z with exponents >= 3 and A^x <= B^y. Columns: A,B,C,x,y,z,gcd.
  - 58,174 rows, which equals the Bill-style count.
  - No row has gcd = 1.
  - 128^5 + 32^7 = 4096^3 is row 467.
- **Signatures:** `data/beal_1e27_reps_signatures.csv` lists 2,023 of them. The most common are (3,4,3) with 30,967 and (3,3,4) with 21,628.
- **Classes proved to have no solutions:**
  - (4i,4j,2k), (4i,2j,4k) and (2i,4j,4k): 0 rows.
  - (3i,3j,3k): also 0 rows, but only by construction, since the search assumes FLT(3).
- **Cube check without FLT(3).** `cubecheck.c` finds no A^3 + B^3 = C^3 with C <= 10^8.
  - Controls: it finds 17^3 + 37^3 = 6*21^3, and A = B = C for A^3 + B^3 = 2C^3.

## Leaf R2.H3: a^x + b^y = 2^k with a, b odd

- **Already covered by the 10^27 list.** It contains 86 solutions with c = 2^k (k <= 89), all with even bases.
- **Dedicated search.** `h3search2.c` uses residue filters over all k at once; `h3verify.py` re-checks every survivor exactly.
- **Result.** **No odd-base solution with 2^k <= 2^168**, for any exponents >= 3 and without assuming gcd(x,y) = 1.
  - The run took 11,242 s on 12 threads.
  - 66,538 filter survivors, all false positives.
- **Validation.** All-bases mode reproduces the main search's c = 2^k solutions exactly. The two versions agree up to 2^112.

## Also here

- `BealFamilies.lean`: Beal for every exponent triple with 3 or 4 dividing gcd(x, y, z). In that case there is no solution at all, by Mathlib's FLT for 3 and 4. Axioms: propext, Classical.choice and Quot.sound only.
- `congruence_R2H2R1H3.py`: leaf `BealConjecture.beal_conjecture.R2.H2.R1.H3` (2^(69t+1) + Y^23 != Z^3) has no local obstruction modulo any prime below 6000. Congruences alone cannot close it.
