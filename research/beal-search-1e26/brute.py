# independent brute force: all a <= b perfect powers (exponent >= 3) with a + b = c also one, c <= N
import sys
N = 10 ** int(sys.argv[1])
P = {1}
e = 3
while 2 ** e <= N:
    b = 2
    while b ** e <= N:
        P.add(b ** e); b += 1
    e += 1
L = sorted(P)
sols = set()
for i, a in enumerate(L):
    if 2 * a > N: break
    for b in L[i:]:
        if a + b > N: break
        if a + b in P: sols.add((a, b, a + b))
print('brute: |P| =', len(P), 'solutions =', len(sols))
with open('brute_%s.txt' % sys.argv[1], 'w') as f:
    for s in sorted(sols): f.write('%d %d %d\n' % s)
