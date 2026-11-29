# Leaf BealConjecture.beal_conjecture.R2.H2.R1.H3 (lefttosolve.com):
#   for t > 0 and odd Y, Z:  2*((2^(3t))^23) + Y^23 != Z^3, i.e. 2^(69t+1) + Y^23 != Z^3.
# Search for a purely local (mod q) obstruction: a prime q and a class of t (mod ord_q(2^69)) for which
# no residues Y, Z mod q satisfy the congruence. Result for all primes 5 <= q < 6000: none.
from sympy import primerange, n_order
found = 0
for q in primerange(5, 6000):
    if q in (3, 23): continue
    cubes = {pow(z, 3, q) for z in range(q)}
    p23 = {pow(y, 23, q) for y in range(q)}
    g = pow(2, 69, q)
    o = n_order(g, q) if g != 1 else 1
    for t in range(o):
        v = pow(2, 69 * t + 1, q)
        if not any((v + w) % q in cubes for w in p23):
            found += 1; print('obstruction q =', q, 't mod', o, '=', t)
print('local obstructions found for primes 5 <= q < 6000:', found)
