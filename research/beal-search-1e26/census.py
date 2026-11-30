# Census of the Beal search output: expands every value triple a + b = c (from bealsearch, one
# "a b c" line each) into all its base/exponent representations A^x + B^y = C^z with x, y, z >= 3
# (Durango Bill's convention, so the row count equals the Bill-style count of billcount.py).
#
# A value v = u^g with u not a perfect power (g = "degree") has exactly the representations
# (u^(g/e))^e for the divisors e of g; those with e >= 3 are listed. 1 is skipped (never occurs).
#
# Writes:
#   <out>.csv             columns A,B,C,x,y,z,gcd  (gcd = gcd(A,B,C)); A^x <= B^y
#   <out>_signatures.csv  columns x,y,z,count with x <= y (the two summands are unordered)
# and prints the checks of the proved classes:
#   (3i,3j,3k) and the (4i,4j,2k) family (any order of the 4,4,2 pattern) must have count 0.
# Usage: python3 census.py data/solutions_1e27.txt out_prefix
import sys, csv
from math import gcd
from collections import Counter
from sympy import integer_nthroot

def degree(v):
    # largest g with v a perfect g-th power
    for g in range(v.bit_length(), 1, -1):
        r, ok = integer_nthroot(v, g)
        if ok:
            return r, g
    return v, 1

memo = {}
def reps(v):
    if v not in memo:
        if v == 1:
            raise SystemExit("value 1 in a solution: handle separately")
        u, g = degree(v)
        memo[v] = [(u ** (g // e), e) for e in range(3, g + 1) if g % e == 0]
    return memo[v]

triples = [tuple(map(int, l.split())) for l in open(sys.argv[1])]
out = sys.argv[2]
rows = []
for a, b, c in triples:
    assert a <= b and a + b == c
    ra, rb, rc = reps(a), reps(b), reps(c)
    pairs = [(p, q) for i, p in enumerate(ra) for j, q in enumerate(rb) if a != b or i <= j]
    for (A, x), (B, y) in pairs:
        for C, z in rc:
            rows.append((A, B, C, x, y, z, gcd(gcd(A, B), C)))

with open(out + ".csv", "w", newline="") as f:
    w = csv.writer(f); w.writerow(["A", "B", "C", "x", "y", "z", "gcd"]); w.writerows(rows)
sig = Counter((min(x, y), max(x, y), z) for A, B, C, x, y, z, g in rows)
with open(out + "_signatures.csv", "w", newline="") as f:
    w = csv.writer(f); w.writerow(["x", "y", "z", "count"])
    for s, n in sorted(sig.items(), key=lambda t: (-t[1], t[0])): w.writerow([*s, n])

print(f"value triples: {len(triples)}  representation rows (Bill-style): {len(rows)}  signatures: {len(sig)}")
print(f"gcd(A,B,C) = 1 rows (Beal counterexamples): {sum(r[6] == 1 for r in rows)}")
d = lambda n, m: n % m == 0
checks = {
    "(3i,3j,3k)": lambda x, y, z: d(x, 3) and d(y, 3) and d(z, 3),
    "(4i,4j,2k)": lambda x, y, z: d(x, 4) and d(y, 4) and d(z, 2),
    "(4i,2j,4k)": lambda x, y, z: d(x, 4) and d(y, 2) and d(z, 4),
    "(2i,4j,4k)": lambda x, y, z: d(x, 2) and d(y, 4) and d(z, 4),
}
for name, f in checks.items():
    hit = [r for r in rows if f(*r[3:6])]
    print(f"class {name}: {len(hit)} rows", hit[:3])
# value-level form of the 3-class: all three values perfect cubes
print("value triples with a, b, c all cubes:", sum(all(integer_nthroot(v, 3)[1] for v in t) for t in triples))
want = (128, 32, 4096, 5, 7, 3)
print("128^5 + 32^7 = 4096^3 present:", any(r[:6] == want for r in rows))
print("top signatures:", sig.most_common(12))
