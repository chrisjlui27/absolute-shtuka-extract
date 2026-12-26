"""Checks on genuine (non-infinitesimal) distributions and over the reals."""
import itertools, math, random
from mpmath import mp, ellipfun, log, mpf, sqrt, gamma, pi as PI
random.seed(0)
print("== real lemniscate entropy S = sl(H) ==")
mp.dps = 30
sl = lambda u: mp.re(ellipfun('sn', u, m=-1))
varpi = gamma(mpf(1)/4)**2/(2*sqrt(2*PI))
for n in (1, 2, 3): print(f" {n} fair coins: S = {float(sl(n*log(2))):.3f}")
print(f" peak at {float(varpi/2/log(2)):.3f} bits, period {float(2*varpi/log(2)):.3f} bits")
H = lambda d: -sum(x*log(x) for x in d)
def rd(k):
    v = [mpf(random.random())**8 for _ in range(k)]; v[0] = 30; s = sum(v); return [x/s for x in v]
a, b = rd(3), rd(4); ab = [x*y for x in a for y in b]
Fl = lambda x, y: (x*sqrt(1-y**4)+y*sqrt(1-x**4))/(1+x*x*y*y)
print(" composability error:", float(abs(sl(H(ab))-Fl(sl(H(a)), sl(H(b))))))

print("== Teichmuller sum vs Leinster entropy mod p ==")
def teich(a, p, k):
    M = p**k; a %= M
    for _ in range(k): a = pow(a, p, M)
    return a
for p in (3, 5, 7, 11):
    k = 4; M = p**k; bad = 0; tot = 0; badmult = 0
    for n in (2, 3, 4):
        for d in itertools.product(range(p), repeat=n):
            if sum(d) % p != 1: continue
            u = sum(teich(a, p, k) for a in d if a) % M
            lift = list(d); lift[0] += 1-sum(d)                      # integer lift with sum exactly 1
            Hl = ((1-sum(a**p for a in lift))//p) % p                # Leinster
            tot += 1; bad += ((1-u)//p) % p != Hl
    print(f" p={p}: (1-u)/p = H_Leinster mod p on {tot} distributions, failures {bad}")

print("== supersingular curve y^2 = x^3 - x at 3: no 3-torsion points ==")
# F_9 = F_3[i]
els = [(a, b) for a in range(3) for b in range(3)]
mul = lambda u, v: ((u[0]*v[0]-u[1]*v[1]) % 3, (u[0]*v[1]+u[1]*v[0]) % 3)
sub = lambda u, v: ((u[0]-v[0]) % 3, (u[1]-v[1]) % 3)
n9 = 1+sum(1 for X in els for Y in els if mul(Y, Y) == sub(mul(X, mul(X, X)), X))
n3 = 1+sum(1 for X in range(3) for Y in range(3) if (Y*Y-X**3+X) % 3 == 0)
print(f" #E(F_3) = {n3}, #E(F_9) = {n9}; both prime to 3")
