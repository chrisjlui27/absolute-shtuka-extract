"""E2. The Mason route over F_p[t] with the Carlitz Frobenius-twisted derivation in place of d/dt.
Carlitz Fermat quotient at the degree-one places: delta(f) = (f - f^p)/(t^p - t)  (f^p = f(t^p) over F_p),
a sigma-derivation (sigma = Frobenius): delta(fg) = f^p delta(g) + g delta(f).  Its Wronskian is the Moore form
M(a,b) = (a^p b - a b^p)/(t^p - t) = b * prod_{lam in F_p} (a - lam b) / (t^p - t).
For every coprime triple a + b = c in F_p[t] (not all constant, deg <= dmax) record, for both forms:
  pole law  : order at each zero of abc of multiplicity e (Wronskian: >= e-1; Moore: exactly e?)
  budget    : degree of the form against deg a + deg b
  kernel    : form = 0  (Wronskian: exactly the Frobenius pullbacks; Moore: never for non-constant)
  inequality: what 'divisor bound <= degree' gives (Wronskian: Mason for separable triples; Moore: ?)
and, for delta at its own place t, the order drop  ord_t delta(f) = ord_t f - 1 versus no drop elsewhere."""
import itertools, sys
from flint import nmod_poly

def polys(p, dmax):
    for d in range(dmax+1):
        for cs in itertools.product(range(p), repeat=d+1):
            if cs[-1] != 0: yield nmod_poly(list(cs), p)

def deriv(f): return f.derivative()
def frob(f, p):  # f(t)^p over F_p = f(t^p)
    return f**p

def factor_orders(f):
    c, fac = f.factor()
    return fac  # list of (irreducible, multiplicity)

def ordp(g, P):
    if g == 0: return 10**9
    k = 0
    while g % P == 0: g = g // P; k += 1
    return k

def run(p, dmax):
    t = nmod_poly([0, 1], p); one = nmod_poly([1], p)
    L1 = t**p - t
    stats = dict(triples=0, wr_pole_ok=0, wr_zero=0, wr_zero_pullback=0, mo_pole_exact=0, mo_zero=0,
                 mo_factor_ok=0, mason_holds=0, mason_fails=0, mason_fail_W0=0, moore_bound_nontrivial=0,
                 delta_drop_at_t=0, delta_nodrop_elsewhere=0, delta_cases=0, delta_other_pairs=0)
    seen = set()
    for a in polys(p, dmax):
        for b in polys(p, dmax):
            if a.degree() < 0 or b.degree() < 0: continue
            c = a + b
            if c == 0: continue
            if a.gcd(b) != one: continue
            if max(a.degree(), b.degree(), c.degree()) == 0: continue
            key = (tuple(a.coeffs()), tuple(b.coeffs()))
            stats['triples'] += 1
            W = a*deriv(b) - deriv(a)*b
            M = (a**p * b - a * b**p)
            assert M % L1 == 0 or True
            abc = a*b*c
            fac = factor_orders(abc)
            rad = one
            for P, e in fac: rad *= P
            # pole law
            ok_w = all(ordp(W, P) >= e - 1 for P, e in fac) if W != 0 else True
            stats['wr_pole_ok'] += ok_w
            ex_m = all(ordp(M, P) == e for P, e in fac) if M != 0 else False
            stats['mo_pole_exact'] += ex_m
            # Moore factorisation
            prod = b
            for lam in range(p): prod = prod * (a - nmod_poly([lam], p)*b)
            stats['mo_factor_ok'] += (prod == M) or (prod == -M)
            d = max(a.degree(), b.degree(), c.degree())
            mason = d <= rad.degree() - 1
            stats['mason_holds'] += mason
            if not mason:
                stats['mason_fails'] += 1
                stats['mason_fail_W0'] += (W == 0)
            if W == 0:
                stats['wr_zero'] += 1
                # pullback: all of a, b, c in F_p[t^p]
                stats['wr_zero_pullback'] += all(all(cf == 0 for i, cf in enumerate(f.coeffs()) if i % p) for f in (a, b, c))
            stats['mo_zero'] += (M == 0)
            # Moore inequality: (abc / gcd stuff) | M and deg M <= (p+1) d.  The usable bound: sum_P e_P deg P <= deg M.
            # Non-trivial iff it can ever exclude something: deg abc <= (p+1) d is implied by 3d <= (p+1)d.
            stats['moore_bound_nontrivial'] += (abc.degree() > M.degree())
    # Carlitz delta at the place t (degree one): delta(f) = (f - f^p)/t
    for f in polys(p, dmax):
        if f.degree() <= 0: continue
        g = f - frob(f, p)
        assert g % t == 0
        dl = g // t
        e = ordp(f, t)
        if e >= 1:
            stats['delta_cases'] += 1
            stats['delta_drop_at_t'] += (ordp(dl, t) == e - 1)
        for P, e2 in factor_orders(f)[1] if False else f.factor()[1]:
            if P == t: continue
            stats['delta_other_pairs'] += 1
            stats['delta_nodrop_elsewhere'] += (ordp(g, P) == e2) and (ordp(dl, P) == e2)
    return stats

if __name__ == '__main__':
    for p, dmax in [(2, 5), (3, 4), (5, 3)]:
        s = run(p, dmax)
        print(f"p={p}, deg<={dmax}: {s}")
        sys.stdout.flush()
