# Counts per limit 10^k from a solution list "a b c" (values, a <= b, c = a + b, all perfect powers with
# exponent >= 3). Prints (1) distinct value triples and (2) the count in Durango Bill's convention:
# each representation X^Y (Y >= 3) is a separate term; a solution is an unordered pair of terms
# {t1, t2} (t1 = t2 allowed) with a term t3 such that value(t1) + value(t2) = value(t3).
# Usage: python3 billcount.py solutions.txt kmin kmax
import sys
from sympy import integer_nthroot
def reps(v):
    if v == 1: return 1
    r, e = 0, 3
    while 2 ** e <= v:
        if integer_nthroot(v, e)[1]: r += 1
        e += 1
    return r
S = [tuple(map(int, l.split())) for l in open(sys.argv[1])]
for k in range(int(sys.argv[2]), int(sys.argv[3]) + 1):
    L = 10 ** k; vt = 0; bill = 0
    for a, b, c in S:
        if c > L: continue
        vt += 1
        ra, rb, rc = reps(a), reps(b), reps(c)
        bill += (ra * (ra + 1) // 2 if a == b else ra * rb) * rc
    print(f'10^{k}: value triples {vt}, Bill-style count {bill}')
