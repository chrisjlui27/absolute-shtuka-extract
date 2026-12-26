"""Distribution-level lemniscate entropy mod 3.

pi = (pi_1,...,pi_n), sum = 1, entries in R = F_3[t]/(t^m), all but one entry divisible by t.
u(pi)   = sum of Teichmuller lifts [pi_i] in W(R)          (multiplicative under tensor product)
Lam(pi) = V^{-1} log u(pi) = (lam_0, lam_1, lam_2, ...)    (additive Witt vector; lam_0 = -Leinster H)
L(pi)   = lam_0  (-)  lam_1^3  (+)  lam_2^9  (-) ...       (sums in the 3-typical lemniscate law G)
Claims tested: L(pi (x) rho) = G(L(pi), L(rho));  L(pi^{(x)3}) = -L(pi)^9;
               lam_1(pi (x) rho) = lam_1 + lam_1' - C_3(lam_0, lam_0').
W(R) is computed through ghost components of lifts to Z[t] (sum of lifts exactly 1)."""
import random, sys
from fractions import Fraction as Fr
import sympy as sp
p, m = 3, 27
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)

def mul(a, b):
    out = [0]*m
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:m-i]):
                if y: out[i+j] += x*y
    return out
def add(a, b, s=1): return [x+s*y for x, y in zip(a, b)]
def sc(a, c): return [c*x for x in a]
def pw(a, n):
    r = [1]+[0]*(m-1)
    while n:
        if n & 1: r = mul(r, a)
        a = mul(a, a); n >>= 1
    return r
def log1p(a):  # log(1+a), a = O(t)
    out = [Fr(0)]*m; cur = [1]+[0]*(m-1)
    for n in range(1, m):
        cur = mul(cur, a); out = add(out, sc(cur, Fr((-1)**(n-1), n)))
    return out
def red(a):
    out = []
    for x in a:
        x = Fr(x); assert x.denominator % p, "3 in denominator"
        out.append(x.numerator*pow(x.denominator, -1, p) % p)
    return out

def lam(dist):
    """first three components of V^{-1} log(sum [a_i]), reduced mod 3"""
    g = [None]+[[0]*m for _ in range(3)]
    for a in dist:
        for n in (1, 2, 3): g[n] = add(g[n], pw(a, p**n))
    l = [None]+[log1p([Fr(0)]+g[n][1:]) for n in (1, 2, 3)]
    for n in (1, 2, 3): assert g[n][0] == 1
    w1 = sc(l[1], Fr(1, 3))
    w2 = sc(add(l[2], sc(pw(w1, 3), 3), -1), Fr(1, 9))
    w3 = sc(add(add(l[3], sc(pw(w1, 9), 3), -1), sc(pw(w2, 3), 9), -1), Fr(1, 27))
    return red(w1), red(w2), red(w3)

def tensor(d1, d2): return [mul(a, b) for a in d1 for b in d2]
def rand_dist(k, deg=3):
    small = [[0]+[random.randint(0, 2) for _ in range(deg)]+[0]*(m-1-deg) for _ in range(k)]
    big = [1]+[0]*(m-1)
    for s in small: big = add(big, s, -1)
    return [big]+small

# --- 3-typical lemniscate law G mod 3, total degree <= 26 ---
x, y, z = sp.symbols('x y z')
N = m-1
def trunc(e, N=N):
    P = sp.Poly(sp.expand(e), x, y)
    return sum(c*x**i*y**j for (i, j), c in P.terms() if i+j <= N)
lcoef9 = sp.binomial(4, 2)*sp.Rational(1, 16)/9       # x^9 coefficient of the lemniscate log = 1/24
linv = z
for _ in range(4):                                     # invert l(z) = z + z^9/24 to degree 26
    linv = sp.Poly(sp.expand(z - lcoef9*linv**9), z)
    linv = sum(c*z**k for (k,), c in linv.terms() if k <= N)
zz = x + y + lcoef9*(x**9 + y**9)
G = 0; cur = sp.Integer(1); last = 0
for (k,), c in sorted(sp.Poly(linv, z).terms()):
    while last < k: cur = trunc(cur*zz) if last else zz; last += 1
    G += c*cur
Gt = {mon: int(c.p*pow(int(c.q), -1, p) % p) for mon, c in sp.Poly(sp.expand(G), x, y).terms()}
Gt = {k: v for k, v in Gt.items() if v}
low = {k: v for k, v in Gt.items() if sum(k) == 9}
C9 = sp.Poly(sp.expand(((x+y)**9-x**9-y**9)/3), x, y)
print("G mod 3 = x + y + (degree 9 part) + ...; degree-9 part equals +C_9:",
      low == {mon: int(c) % 3 for mon, c in C9.terms() if int(c) % 3})
print("degrees present in G mod 3 up to 26:", sorted({sum(k) for k in Gt}))

r3 = lambda a: [v % p for v in a]
def Gev(A, B):
    out = [0]*m; pa = {0: [1]+[0]*(m-1)}; pb = {0: [1]+[0]*(m-1)}
    def P(c, M, k):
        while max(c) < k: c[max(c)+1] = r3(mul(c[max(c)], M))
        return c[k]
    for (i, j), c in Gt.items():
        out = add(out, sc(mul(P(pa, A, i), P(pb, B, j)), c))
    return r3(out)
neg = lambda a: [(-v) % p for v in a]
def L(dist):
    l0, l1, l2 = lam(dist)
    return Gev(Gev(l0, neg(r3(pw(l1, 3)))), r3(pw(l2, 9))), (l0, l1, l2)

def show(a, k=14): return " + ".join(f"{c}t^{i}" for i, c in enumerate(a[:k]) if c) or "0"
ok = True
for trial in range(4):
    pi, rho = rand_dist(2), rand_dist(2)
    Lp, (a0, a1, a2) = L(pi); Lr, (b0, b1, b2) = L(rho); Lpr, (c0, c1, c2) = L(tensor(pi, rho))
    t1 = Lpr == Gev(Lp, Lr)
    t2 = c0 == r3(add(a0, b0))
    C3 = r3(mul(mul(a0, b0), add(a0, b0)))
    t3 = c1 == r3(add(add(a1, b1), C3, -1))
    t4 = c0 != Gev(a0, b0)                      # Leinster alone does not obey the lemniscate law
    t5 = Lpr != r3(add(Lp, Lr))                 # and L is not additive
    d = r3(add(add(Lpr, Lp, -1), Lr, -1)); c3c = r3(pw(C3, 3))
    first = next(i for i, v in enumerate(d) if v)
    t6 = d[:first+1] == c3c[:first+1]
    print(f"trial {trial}: lemniscate law {t1} | lam_0 additive {t2} | lam_1 carry rule {t3} | "
          f"lam_0 alone fails law {t4} | L not additive {t5} | defect leads with C_3(lam0,lam0')^3 {t6} (order t^{first})")
    ok &= t1 and t2 and t3 and t6
pi = rand_dist(1, deg=2)
Lp, (a0, a1, a2) = L(pi)
L3, _ = L(tensor(tensor(pi, pi), pi))
print("three iid copies: L = -L^9:", L3 == neg(r3(pw(Lp, 9))), "| nonzero:", any(L3))
print("example pi small entry:", show(pi[1]))
print("  lam_0 = -H(pi) =", show(a0)); print("  lam_1 =", show(a1)); print("  L(pi)  =", show(Lp, 27))
print("  L - lam_0 =", show(r3(add(Lp, a0, -1)), 27))
print("ALL PASS" if ok else "FAILURE")
