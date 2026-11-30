# Exact re-check of h3search survivors "a e k mask": T1 = a^e, T2 = 2^k - T1; a solution iff T2 >= 1
# is a perfect power with exponent >= 3. Prints every solution as "T1 T2 k" (T1, T2 as values, sorted)
# and a summary. Usage: python3 h3verify.py survivors.txt [solutions_out.txt]
import sys
from sympy import integer_nthroot

def is_pow3plus(v):
    if v == 1: return True
    return any(integer_nthroot(v, e)[1] for e in range(3, v.bit_length() + 1))

sols = set(); n = bad = 0
for line in open(sys.argv[1]):
    a, e, k, mask = map(int, line.split()); n += 1
    t1 = a ** e; t2 = (1 << k) - t1
    if t2 >= 1 and is_pow3plus(t2): sols.add((min(t1, t2), max(t1, t2), k))
    else: bad += 1
for s in sorted(sols, key=lambda t: (t[2], t[0])): print(*s)
odd = [s for s in sols if s[0] % 2]
print(f"# survivors {n}, filter false positives {bad}, distinct solutions {len(sols)}, with odd terms {len(odd)}", file=sys.stderr)
if len(sys.argv) > 2:
    with open(sys.argv[2], "w") as f:
        for s in sorted(sols, key=lambda t: (t[2], t[0])): f.write(f"{s[0]} {s[1]} {1 << s[2]}\n")
