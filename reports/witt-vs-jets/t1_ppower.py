# T1: is (E_j)^p = d/dx_{j+1}?  (Lean ArtinHasseExponentials.Conj.sIdentity_4)  Witt vs jets.
import sympy as sp, random
from wittjet import Model
random.seed(1)
def rnd(M, deg=3):
    return sum(random.randrange(M.p) * sp.Mul(*[v**random.randrange(deg+1) for v in M.x]) for _ in range(5))
for p, n in [(3,2),(5,2),(7,2),(3,3)]:
    for kind in ['witt','jet']:
        M = Model(p, n, kind); ok = True; zero = True
        for t in range(3):
            Q = rnd(M)
            for j in [n-2]:
                R = Q
                for _ in range(p): R = M.E(j, R)
                target = sp.Poly(sp.diff(Q, M.x[j+1]), *M.x, modulus=p)
                RR = sp.Poly(R, *M.x, modulus=p)
                ok &= (RR - target).is_zero
                zero &= RR.is_zero
        print(f"p={p} n={n} {kind:4s}: E_j^p == d/dx_(j+1) on 3 random Q, j=n-2 (one below top): {ok};  E_j^p Q == 0 always: {zero}")
# the first-order Witt derivative in direction 0 at n=2, spelled out
M = Model(5, 2, 'witt'); f = sp.Function('f')
print("n=2, p=5: E_0 x1 =", M.E(0, M.x[1]), "  E_0 x0 =", M.E(0, M.x[0]), "  E_1 x1 =", M.E(1, M.x[1]))
