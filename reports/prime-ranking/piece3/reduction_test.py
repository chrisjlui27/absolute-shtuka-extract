"""Piece 3a on classical lattices (Dec 19 2026).
Saturated A, B in Z^N (first rows of random unimodular matrices). T = (A+B)^sat/(A+B), elementary divisors d_i of [A;B].
Prediction (theorem in memo): for every prime p and depth n,
  log_p #(red_{p^n} A + red_{p^n} B) = n*rank(A+B) - sum_i min(n, v_p(d_i))          (join deficit = truncated ranking divisor)
  log_p #(red A cap red B)           = n*rank(A cap B) + sum_i min(n, v_p(d_i))      (meet excess, same number)
so reduction mod p^n commutes with + and cap  <=>  p does not divide #T  <=>  jd_p = 0, at every depth n.
Brute force: subgroups of (Z/p^n)^N enumerated by closure. Run: python3 -I reduction_test.py [trials] [seed]"""
import sys, random, itertools
from sympy import Matrix, factorint
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
trials = int(sys.argv[1]) if len(sys.argv) > 1 else 300
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 7)
N = 3
def unimodular():
    U = Matrix.eye(N)
    for _ in range(6):
        i, j = rng.sample(range(N), 2); c = rng.randint(-4, 4)
        U[i, :] = U[i, :] + c * U[j, :]
    perm = list(range(N)); rng.shuffle(perm)
    return U.extract(perm, list(range(N)))
def span(gens, m):
    S = {tuple([0] * N)}; frontier = list(S)
    gens = [tuple(int(x) % m for x in g) for g in gens]
    while frontier:
        new = []
        for v in frontier:
            for g in gens:
                w = tuple((a + b) % m for a, b in zip(v, g))
                if w not in S: S.add(w); new.append(w)
        frontier = new
    return S
def vp(x, p):
    x = abs(int(x)); k = 0
    while x and x % p == 0: x //= p; k += 1
    return k
cases = ok_join = ok_meet = ok_iff = nontriv = 0; bad = []
combos = [(p, n) for p in (2, 3, 5, 7) for n in (1, 2, 3) if (p ** n) ** N <= 2 * 10 ** 5]
for t in range(trials):
    rA, rB = rng.choice([(1, 1), (1, 2), (2, 1), (2, 2)])
    A = unimodular()[:rA, :]; B = unimodular()[:rB, :]
    M = A.col_join(B); r = M.rank(); rmeet = rA + rB - r
    snf = smith_normal_form(M, domain=ZZ)
    d = [snf[i, i] for i in range(min(snf.shape)) if snf[i, i] != 0]
    for p, n in combos:
        cases += 1
        trunc = sum(min(n, vp(x, p)) for x in d)
        if trunc: nontriv += 1
        m = p ** n
        SA = span([A.row(i) for i in range(rA)], m); SB = span([B.row(i) for i in range(rB)], m)
        Ssum = span([A.row(i) for i in range(rA)] + [B.row(i) for i in range(rB)], m)
        Sint = SA & SB
        import math
        lj = round(math.log(len(Ssum), p)); lm = round(math.log(len(Sint), p))
        j_ok = lj == n * r - trunc; m_ok = lm == n * rmeet + trunc
        iff_ok = ((lj == n * r) and (lm == n * rmeet)) == (vp(math.prod(d), p) == 0)
        ok_join += j_ok; ok_meet += m_ok; ok_iff += iff_ok
        if not (j_ok and m_ok and iff_ok): bad.append((A.tolist(), B.tolist(), p, n, d, lj, lm))
print(f"pairs={trials}  (prime,depth) checks={cases}  with nonzero predicted deficit={nontriv}")
print(f"join size  = n*rank(A+B) - sum min(n, v_p d_i): {ok_join}/{cases}")
print(f"meet size  = n*rank(AcapB) + sum min(n, v_p d_i): {ok_meet}/{cases}")
print(f"reduction commutes with +,cap  <=>  p does not divide #T : {ok_iff}/{cases}")
for b in bad[:10]: print("  mismatch:", b)
