"""Independent checks of the pasted write-ups (tripling table, lemniscate tripling,
c^4(s^9-s), two-state defect, torsion counts at 3, 5, 13)."""
import sympy as sp
from sympy import Rational as Q
x, y, s, e = sp.symbols('x y s e')

def trunc(expr, vars_, N):
    P = sp.Poly(sp.expand(expr), *vars_)
    return sum(c*sp.prod([v**k for v, k in zip(vars_, m)]) for m, c in P.terms() if sum(m) <= N)

print("== 1. tripling table mod 3 ==")
def triple(F):
    two = sp.expand(F(x, x)); return sp.expand(F(two, x))
def mod3(expr, gens):
    return sp.Poly(sp.expand(expr), *gens, modulus=3).as_expr()
print(" additive       :", mod3(triple(lambda a, b: a+b), [x]))
print(" multiplicative :", mod3(triple(lambda a, b: a+b+a*b), [x]))
C3 = lambda a, b: a*b*(a+b)
C9 = lambda a, b: sp.expand(((a+b)**9 - a**9 - b**9)/3)
for name, C in (("bent by C_3", C3), ("bent by C_9", C9)):
    F = lambda a, b, C=C: sp.expand(a+b+e*C(a, b))
    red = lambda z: sp.expand(z).subs(e**2, 0) if False else sp.rem(sp.expand(z), e**2, e)
    # associativity
    lhs = red(F(red(F(x, y)), s)); rhs = red(F(x, red(F(y, s))))
    t = red(F(red(F(x, x)), x))
    print(f" {name}: associative={sp.expand(lhs-rhs)==0}, [3](x) mod 3 =", mod3(t, [x, e]))

print("== 2. lemniscate tripling ==")
# points as (sl, cl) with s^2+c^2+s^2c^2=1
c = sp.symbols('c')
def add(P1, P2):
    s1, c1 = P1; s2, c2 = P2
    return (sp.cancel((s1*c2+s2*c1)/(1-s1*s2*c1*c2)), sp.cancel((c1*c2-s1*s2)/(1+s1*s2*c1*c2)))
def redc(z):  # reduce with c^2=(1-s^2)/(1+s^2)
    num, den = sp.fraction(sp.cancel(z))
    r = lambda p: sp.expand(sp.Poly(p, c).as_expr())
    def sub(p):
        P = sp.Poly(p, c); out = 0
        for (k,), co in P.terms():
            out += co*((1-s**2)/(1+s**2))**(k//2)*c**(k % 2)
        return out
    return sp.cancel(sub(num)/sub(den))
P = (s, c)
P2 = tuple(redc(z) for z in add(P, P))
P3 = tuple(redc(z) for z in add(P2, P))
claim = s*(s**8+6*s**4-3)/(3*s**8-6*s**4-1)
print(" [3](s) =", sp.factor(P3[0]), "| matches write-up:", sp.cancel(P3[0]-claim) == 0)
print(" mod 3: num", sp.Poly(sp.fraction(sp.cancel(claim))[0], s, modulus=3).as_expr(),
      " den", sp.Poly(sp.fraction(sp.cancel(claim))[1], s, modulus=3).as_expr())

print("== 3. c^4(s^9-s) = ([-3](s)-s^9)/3 mod 3 ==")
m3 = -claim
num, den = sp.fraction(sp.cancel(m3 - s**9))
num, den = sp.expand(num), sp.expand(den)
if sp.Poly(den, s).eval(0) < 0: num, den = -num, -den
dnum = sp.Poly(sp.expand(num/3), s, modulus=3); dden = sp.Poly(den, s, modulus=3)
target = sp.Poly(sp.expand((1-s**4)**2*(s**9-s)), s, modulus=3)
print(" delta(s) mod 3 = (", dnum.as_expr(), ")/(", dden.as_expr(), ")  equals c^4(s^9-s):", (dnum - target*dden).is_zero)

print("== 4. lemniscate formal group law, series ==")
N = 23
def log_series(v, N):
    return sum(sp.binomial(2*n, n)*Q(1, 4**n)*v**(4*n+1)/(4*n+1) for n in range(0, N//4+1) if 4*n+1 <= N)
# exp by reversion
t = sp.symbols('t')
def revert(f, v, N):
    g = v
    for _ in range(N):
        g = trunc(g - (trunc(f.subs(v, g), [v], N) - v), [v], N)
    return g
lg = log_series(t, N); ex = revert(lg, t, N)
z = sp.expand(log_series(x, N)+log_series(y, N))
# compose exp(z) truncated in total degree
F = 0; zp = 1
Pex = sp.Poly(ex, t)
coef = {k: cc for (k,), cc in Pex.terms()}
pw = {1: z}
cur = z
z4 = trunc(z**4, [x, y], N)
for k in range(1, N+1, 4):
    if k > 1: cur = trunc(cur*z4, [x, y], N)
    F += coef.get(k, 0)*cur
F = sp.expand(F)
dens = sp.ilcm(*[sp.fraction(cc)[1] for cc in sp.Poly(F, x, y).coeffs()])
print(" denominators of F up to degree", N, ": lcm =", sp.factorint(dens))
F5 = trunc(F, [x, y], 5)
print(" F to degree 5:", F5, "| equals x+y-C_5/2:", sp.expand(F5-(x+y-((x+y)**5-x**5-y**5)/10)) == 0)

print("== 5. two-state defect of delta(s)=([-3]s-s^9)/3 ==")
m3s = sp.series(m3, s, 0, N+1).removeO()
dl = sp.expand((m3s - s**9)/3)
dF = trunc(dl.subs(s, F), [x, y], N) if False else None
# delta(F(x,y)) computed by truncated powers
Pd = sp.Poly(dl, s); out = 0; powF = {0: sp.Integer(1)}
cur = sp.Integer(1); last = 0
for k in sorted(k for (k,), _ in Pd.terms()):
    while last < k:
        cur = trunc(cur*F, [x, y], N); last += 1
    out += Pd.coeff_monomial(s**k)*cur
defect = sp.expand(out - dl.subs(s, x) - dl.subs(s, y))
_P = sp.Poly(defect, x, y)
D3 = sp.Poly({m: (sp.fraction(cc)[0]*pow(int(sp.fraction(cc)[1]), -1, 3)) % 3 for m, cc in _P.terms()}, x, y, modulus=3)
byd = {}
for mon, cc in D3.terms(): byd.setdefault(sum(mon), []).append((mon, cc))
print(" degrees present mod 3 (<=%d):" % N, sorted(byd))
low = sum(cc*x**m[0]*y**m[1] for m, cc in byd[min(byd)])
print(" lowest part:", sp.Poly(low, x, y, modulus=3).as_expr(), "| +-x^3y^3(x^3+y^3):",
      sp.Poly(low - (x*y*(x+y))**3, x, y, modulus=3).is_zero or sp.Poly(low + (x*y*(x+y))**3, x, y, modulus=3).is_zero)

print("== 6. states with zero / nonzero delta ==")
# p=3: all of F_9 (s in Z[i]/3) kills c^4(s^9-s)
cnt = 0
for a in range(3):
    for b in range(3):
        z = complex(a, b)
        # arithmetic in F_9 = F_3[i]
        def mul(u, v): return ((u[0]*v[0]-u[1]*v[1]) % 3, (u[0]*v[1]+u[1]*v[0]) % 3)
        def pw(u, n):
            r = (1, 0)
            for _ in range(n): r = mul(r, u)
            return r
        u = (a, b); s9 = pw(u, 9)
        cnt += (s9 == u)
print(" p=3: F_9 states with s^9=s:", cnt, "of 9")

def delta_states(p, a, b):
    """pi=a+bi primary of norm p; delta(s)=([pi](s)-s^p)/pi mod pi for s in F_p.
    Z[i]/pi^2 = Z/p^2 (i -> r, r^2=-1, a+br=0 mod p); points (sl, cl), cl in a formal
    quadratic extension A+B*c with c^2=(1-s^2)/(1+s^2)."""
    M = p*p
    r = next(r for r in range(M) if (r*r+1) % M == 0 and (a+b*r) % p == 0)
    pi = (a+b*r) % M
    res = {}
    for s0 in range(p):
        try:
            K = (1-s0*s0)*pow(1+s0*s0, -1, M) % M
            qm = lambda U, V: ((U[0]*V[0]+U[1]*V[1]*K) % M, (U[0]*V[1]+U[1]*V[0]) % M)
            qa = lambda U, V, sg=1: ((U[0]+sg*V[0]) % M, (U[1]+sg*V[1]) % M)
            def qi(U):
                n = (U[0]*U[0]-U[1]*U[1]*K) % M; ni = pow(n, -1, M)
                return (U[0]*ni % M, -U[1]*ni % M)
            one = (1, 0); zero = (0, 0)
            def padd(P1, P2):
                s1, c1 = P1; s2, c2 = P2
                ss = qm(s1, s2); cc = qm(c1, c2); pr = qm(ss, cc)
                return (qm(qa(qm(s1, c2), qm(s2, c1)), qi(qa(one, pr, -1))), qm(qa(cc, ss, -1), qi(qa(one, pr))))
            def pmul(n, P):
                R = (zero, one)
                for _ in range(abs(n)): R = padd(R, P)
                return (qa(zero, R[0], -1), R[1]) if n < 0 else R
            P = ((s0, 0), (0, 1))
            iP = (qm((r, 0), P[0]), qi(P[1]))
            R = padd(pmul(a, P), pmul(b, iP))
            assert R[0][1] == 0
            d = (R[0][0]-pow(s0, p, M)) % M
            assert d % p == 0
            res[s0] = (d//p)*pow(pi//p if pi % p == 0 else 1, -1, p) % p
        except ValueError:
            res[s0] = None
    return res
for p, a, b in ((5, -1, 2), (13, 3, 2), (17, 1, 4)):
    assert a*a+b*b == p and (a-1) % 2 == 0 and (a-1+b) % 4 == 0
    r = delta_states(p, a, b)
    nz = sum(1 for v in r.values() if v not in (0, None)); und = [k for k, v in r.items() if v is None]
    print(f" p={p}, pi={a}+{b}i: nonzero delta at {nz} of {p} states; undefined (pole of cl) at {und}; values {r}")
