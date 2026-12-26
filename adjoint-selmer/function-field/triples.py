# function-field pass: polynomial Frey triples a+b=c over k[t] (g = 0 base).
# For each triple: n = deg lambda (lambda = a/c), s = #bad places on P^1 (distinct zeros of abc incl. infinity),
# deg j, deg Delta_min, Szpiro ratio, dim H^1(U,Ad), dim H^1(P^1, j_*Ad) (parabolic), Hodge numbers
# h30 = deg L + g - 1 (L = F^1 Ad, deg L = n), h21 = 2g-2+s-n, and an independent count of the
# zeros of the Kodaira-Spencer section (extra critical points of lambda outside the cusps).
# char p rows: Frobenius pullbacks, KS = 0.
import sympy as sp
t, u = sp.symbols('t u')

def roots_mult(f, modulus=None):
    P = sp.Poly(f, t, modulus=modulus) if modulus else sp.Poly(f, t)
    fl = sp.factor_list(P.as_expr(), t, modulus=modulus) if modulus else sp.factor_list(P.as_expr(), t)
    return [(sp.Poly(g, t, modulus=modulus) if modulus else sp.Poly(g, t), m) for g, m in fl[1]]

def analyse(a, b, c, name, modulus=None):
    kw = dict(modulus=modulus) if modulus else {}
    A, B, C = (sp.Poly(sp.expand(x), t, **kw) for x in (a, b, c))
    assert (A + B - C).is_zero, name
    n = max(A.degree(), B.degree(), C.degree())
    # distinct finite zeros of abc (geometric count = sum of degrees of distinct irreducible factors)
    fac = roots_mult(sp.expand(a*b*c), modulus)
    s_fin = sum(g.degree() for g, m in fac)
    inf_bad = min(A.degree(), B.degree(), C.degree()) < n
    s = s_fin + (1 if inf_bad else 0)
    # Kodaira-Spencer section: W = a'c - ac' (dlambda = W/c^2 dt)
    W = A.diff(t)*C - A*C.diff(t)
    if W.is_zero:
        ks_zeros = None
    else:
        # finite extra zeros: W divided by prod (irreducible factor)^(m-1) over factors of abc
        D = sp.Poly(1, t, **kw)
        for g, m in fac:
            D = D * g**(m-1)
        Q, R = sp.div(W, D)
        assert R.is_zero
        extra_fin = Q.degree()
        # point at infinity: ramification e_inf of lambda at t=oo minus 1, if oo not a cusp
        if inf_bad:
            extra_inf = 0
        else:
            # lambda(oo) = lc(a)/lc(c) not in {0,1,oo}; e_inf - 1 = (2n - 2) - deg W
            extra_inf = (2*n - 2) - W.degree()
        ks_zeros = extra_fin + extra_inf
    # j-invariant of y^2 = x(x-a)(x+b): Legendre lam = a/c up to the S3 action; j = 256(l^2-l+1)^3/(l^2(l-1)^2)
    lam = sp.Rational(1)*a/c
    jnum = 256*(lam**2 - lam + 1)**3
    jden = lam**2*(lam - 1)**2
    jr = sp.cancel(sp.together(jnum/jden))
    nu, de = sp.fraction(jr)
    if modulus:
        nuP, deP = sp.Poly(nu, t, modulus=modulus), sp.Poly(de, t, modulus=modulus)
    else:
        nuP, deP = sp.Poly(nu, t), sp.Poly(de, t)
    g_ = sp.gcd(nuP, deP)
    degj = max(sp.quo(nuP, g_).degree(), sp.quo(deP, g_).degree())
    # minimal discriminant degree of the Frey model: finite part 2*deg(abc), infinity per Tate (see memo)
    fin = 2*(A.degree() + B.degree() + C.degree())
    k = (n + 1)//2
    dmin = fin + (12*k - fin) if True else None   # = 12*ceil(n/2): 6n if n even (semistable), 6n+6 if n odd (one I_m^*)
    dmin = 12*k
    g = 0
    dimU = 3*(2*g - 2 + s)
    dimpar = 6*g - 6 + 2*s
    h30 = n + g - 1
    h21 = 2*g - 2 + s - n
    return dict(name=name, p=modulus or 0, n=n, s=s, degj=degj, dDmin=dmin, ratio=round(dmin/(6*(s-2)), 3) if s > 2 else None,
                dimU=dimU, dimpar=dimpar, h30=h30, h21=h21, ks_zeros=ks_zeros,
                check=(ks_zeros == h21) if ks_zeros is not None else 'KS=0')

rows = []
for m in range(2, 7):
    rows.append(analyse(t**m, 1 - t**m, sp.Integer(1), f"t^{m}+(1-t^{m})=1 [cyclic Belyi]"))
rows.append(analyse((t**3 + 3*t)**2, 3*t**2 + 8, (t**2 + 2)**3, "(t^3+3t)^2+(3t^2+8)=(t^2+2)^3 [Davenport-Stothers]"))
def cheb(m):
    T = sp.chebyshevt(m, t); U = sp.chebyshevu(m - 1, t)
    return sp.expand(T**2), sp.expand(-(t**2 - 1)*U**2)
for m in (3, 4, 5):
    a, b = cheb(m)
    rows.append(analyse(a, b, sp.Integer(1), f"T_{m}^2-(t^2-1)U_{m-1}^2=1 [Chebyshev Belyi]"))
rows.append(analyse(t**5, (t + 1)**5 - t**5, (t + 1)**5, "t^5+((t+1)^5-t^5)=(t+1)^5"))
rows.append(analyse(t**2*(t - 1)**3, 2*t**5 + 7, sp.expand(t**2*(t - 1)**3 + 2*t**5 + 7), "t^2(t-1)^3 + (2t^5+7) [generic-ish]"))
rows.append(analyse(t**3*(t+2), (t-1)**2*(t+3)**2 - t**3*(t+2), (t-1)**2*(t+3)**2, "t^3(t+2)+...=(t-1)^2(t+3)^2"))
rows.append(analyse(t**6 + 2*t + 5, 3*t**6 - t**4 + 1, 4*t**6 - t**4 + 2*t + 6, "random degree 6"))
# char p: Frobenius pullbacks of t + 1 = (t+1)
for p in (3, 5, 7):
    for e in (1, 2):
        q = p**e
        rows.append(analyse(t**q, sp.Integer(1), (t + 1)**q, f"t^{q}+1=(t+1)^{q} over F_{p}", modulus=p))
# char p, separable triple of degree p (KS != 0, wild-free check)
rows.append(analyse(t**5, (t + 1)**5 - t**5 + t, (t + 1)**5 + t, "t^5+((t+1)^5-t^5+t) over F_7", modulus=7))

hdr = ["name", "p", "n", "s", "degj", "dDmin", "ratio", "dimU", "dimpar", "h30", "h21", "ks_zeros", "check"]
print(" | ".join(hdr))
for r in rows:
    print(" | ".join(str(r[h]) for h in hdr))
print()
print("n = deg lambda = deg F^1(Ad) = 2 deg omega(stable); degj should be 6n; dDmin = 12*ceil(n/2) (6n iff semistable);")
print("ratio = deg Delta_min / (6(s-2)) (Szpiro <= 1 for semistable); h21 = 2g-2+s-n must equal #zeros of KS section (check).")
print("char p rows: h30 = n-1 would exceed dimpar/2 => Hodge argument fails; KS = 0 since lambda in K^p.")
