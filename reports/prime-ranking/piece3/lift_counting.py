"""Piece 3b counting test (Dec 19 2026): cost of ONE global object reducing to prescribed local models at all primes of S.
Lines in Q^2 (r=1, N=2). Local model at p = a point [1:m_p] of P^1(F_p). Global lift = primitive (x,y) with y = m_p x mod p for all p in S.
Lifts form the lattice {(x,y): y = m x mod P}, P = prod S, covolume P; minimal height = shortest vector (Gauss reduction).
Counting bound (memo): log H_min >= (r(N-r)/N) * sum log p - O(1) = 0.5 * sum log p for a positive proportion of choices.
Compare: independent random local models vs 'uniform' ones (all reductions of one fixed global line)."""
import random, math
from sympy import primerange
from sympy.ntheory.modular import crt
def shortest(P, m):
    u, v = (1, m % P), (0, P)
    n = lambda w: w[0] * w[0] + w[1] * w[1]
    while True:
        if n(v) < n(u): u, v = v, u
        k = round((u[0] * v[0] + u[1] * v[1]) / n(u))
        if k == 0: return u
        v = (v[0] - k * u[0], v[1] - k * u[1])
rng = random.Random(3)
primes = list(primerange(101, 2000))
print(" #S   sum log p   0.5*sum   random: mean log H (min,max) over 50   uniform (line (2,7)): log H")
for k in (1, 2, 4, 8, 16, 32, 64):
    S = primes[:k]; P = math.prod(S); L = sum(math.log(p) for p in S)
    hs = []
    for _ in range(50):
        m = int(crt(S, [rng.randrange(p) for p in S])[0])
        u = shortest(P, m); hs.append(math.log(max(abs(u[0]), abs(u[1]))))
    mu = int(crt(S, [7 * pow(2, -1, p) % p for p in S])[0])
    uu = shortest(P, mu)
    print(f"{k:3d}  {L:10.1f}  {0.5*L:8.1f}   {sum(hs)/len(hs):8.1f} ({min(hs):.1f},{max(hs):.1f})   {math.log(max(abs(uu[0]),abs(uu[1]))):.2f}")
