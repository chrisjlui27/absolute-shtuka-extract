"""E1. Which structure makes the release's elimination cheap?  (Carlitz-derivative thread, Dec 25 2026)
Track 48's test (idealDep(c,Q) = ideal of all D_I Q, D_I = coefficient of y^I in Q(x +_G y), weight(I) <= c;
question: least c whose ideal contains a nonzero polynomial in the residue digit x0 alone), run on five
translation groups G of digit vectors over F_p:
  witt    W_2: Witt addition (carry S1 = -(1/p) sum binom(p,i) x^i y^(p-i)) -- Z_p, e = 1, clause 4's leg t - p
  jet     dual numbers: coordinatewise
  carlitz F_q[T]-typical Witt vectors at a place P (ghost w1 = x0^Q + P x1): addition derived from the ghost
          map below; it comes out coordinatewise (equal characteristic: no additive carry)
  g1      Frobenius pushout of W_2: (x0+y0, z+w+S1(x0,y0)^p) -- same F_pbar-points as W_2, same Teichmuller
          defect up to Frobenius, different coordinate ring
  ram2    O = Z_p[pi], pi^2 = p, mod pi^3, digits (a0, b0, a1) = pi-digits 0,1,2: carry from pi-digit 0 lands
          in pi-digit 2, pi-digit 1 is a separate chain
Weights: the grading that makes the addition law homogeneous, top digit normalised to 1."""
import sympy as sp, itertools, sys
from wittjet import witt_add_polys

class G:
    def __init__(self, p, name, x, y, S, wts):
        self.p, self.name, self.x, self.y, self.S, self.w = p, name, x, y, S, [sp.Rational(w) for w in wts]
        self.n = len(x)
    def weight(self, I): return sum(self.w[j]*I[j] for j in range(self.n))
    def D(self, I, Q):
        sub = {self.x[i]: self.S[i] for i in range(self.n)}
        R = sp.Poly(sp.expand(Q.subs(sub, simultaneous=True)), *self.y)
        c = R.coeff_monomial(sp.Mul(*[self.y[j]**I[j] for j in range(self.n)]))
        return sp.Poly(c, *self.x, modulus=self.p).as_expr()

def S1(p, a, b):
    return sp.expand(-sum(sp.binomial(p, i)//p * a**i * b**(p-i) for i in range(1, p)))

def models(p):
    out = {}
    x0, x1, y0, y1 = sp.symbols('x0 x1 y0 y1')
    _, _, S = witt_add_polys(p, 2)
    S = [sp.Poly(s, *_ , modulus=p).as_expr() if False else s for s in S]
    xw, yw, Sw = witt_add_polys(p, 2)
    sub = {xw[0]: x0, xw[1]: x1, yw[0]: y0, yw[1]: y1}
    out['witt'] = G(p, 'witt', [x0, x1], [y0, y1], [s.subs(sub, simultaneous=True) for s in Sw], [sp.Rational(1, p), 1])
    out['jet'] = G(p, 'jet', [x0, x1], [y0, y1], [x0+y0, x1+y1], [sp.Rational(1, p), 1])
    # Carlitz / F_q[T]-typical: ghost w0 = x0, w1 = x0^Q + P*x1 with Q = p (degree-1 place, q = p).
    P = sp.Symbol('P')
    s0 = x0 + y0
    num = sp.expand(x0**p + P*x1 + y0**p + P*y1 - s0**p)          # = P*S_1 must hold
    num_modp = sp.Poly(num, x0, x1, y0, y1, P, modulus=p).as_expr()
    s1 = sp.cancel(num_modp / P)
    out['carlitz'] = G(p, 'carlitz', [x0, x1], [y0, y1], [s0, sp.expand(s1)], [sp.Rational(1, p), 1])
    out['_carlitz_derivation'] = (num, num_modp, s1)
    z, w = sp.symbols('z w')
    out['g1'] = G(p, 'g1', [x0, z], [y0, w], [x0+y0, z + w + S1(p, x0, y0)**p], [sp.Rational(1, p*p), 1])
    a0, b0, a1, c0, d0, c1 = sp.symbols('a0 b0 a1 c0 d0 c1')
    out['ram2'] = G(p, 'ram2', [a0, b0, a1], [c0, d0, c1], [a0+c0, b0+d0, a1+c1+S1(p, a0, c0)],
                    [sp.Rational(1, p), sp.Rational(1, p), 1])
    return out

def indices(M, c):
    rng = [range(int(c / M.w[j]) + 1) for j in range(M.n)]
    return [I for I in itertools.product(*rng) if M.weight(I) <= c]

def elim(M, gens):
    gens = [g for g in gens if g != 0]
    if not gens: return None
    Gb = sp.groebner(gens, *reversed(M.x), order='lex', modulus=M.p)
    free = [g for g in Gb.exprs if not (sp.Poly(g, *M.x).free_symbols - {M.x[0]})]
    return free[0] if free else None

def min_cost(M, Q, cs):
    for c in cs:
        h = elim(M, [M.D(I, Q) for I in indices(M, c)])
        if h is not None: return c, h
    return None, None

if __name__ == '__main__':
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    Ms = models(p)
    num, nump, s1 = Ms['_carlitz_derivation']
    print(f"p = {p}")
    print(f"Carlitz ghost: x0^Q + P x1 + y0^Q + P y1 - (x0+y0)^Q = P*S1 needs, over Z: {sp.factor(num)}")
    print(f"  mod p this is {nump}, so S1 = {s1}: coordinatewise, no additive carry")
    # Teichmuller defect [s]+[1-s]-1 on the relation line, digit 1 (Witt: S1(s,1-s); carlitz: 0; g1: S1^p)
    s = sp.Symbol('s')
    dW = sp.Poly(S1(p, s, 1-s), s, modulus=p)
    print(f"Teichmuller defect digit 1 on s+t=1:  witt {dW.as_expr()}   carlitz/jet 0   g1 = (witt)^p   ram2: lands in pi-digit 2, same polynomial")
    print()
    cs = [sp.Rational(k, p*p) for k in range(0, 4*p*p+1)]
    tests = {
      'witt': lambda M: [('x1', M.x[1]), ('x1^2', M.x[1]**2), ('x1^3', M.x[1]**3), ('x1^3+x0*x1', M.x[1]**3 + M.x[0]*M.x[1])],
    }
    tests['jet'] = tests['witt']; tests['carlitz'] = tests['witt']
    tests['g1'] = lambda M: [('z', M.x[1]), ('z^2', M.x[1]**2), ('z^3', M.x[1]**3), ('z^3+x0*z', M.x[1]**3 + M.x[0]*M.x[1])]
    tests['ram2'] = lambda M: [('a1 (pi-digit 2)', M.x[2]), ('a1^2', M.x[2]**2), ('b0 (pi-digit 1)', M.x[1]),
                               ('b0^2', M.x[1]**2), ('a1 + b0^2', M.x[2] + M.x[1]**2), ('a1*b0', M.x[2]*M.x[1])]
    print("least derivative weight c with idealDep(c,Q) ∩ F_p[x0] ≠ 0  (weights: homogeneous grading, top digit 1)")
    for name in ['witt', 'jet', 'carlitz', 'g1', 'ram2']:
        M = Ms[name]
        print(f" {name}: weights {dict(zip(map(str, M.x), map(str, M.w)))}")
        for lab, Q in tests[name](M):
            c, h = min_cost(M, Q, cs)
            hs = sp.factor(h, modulus=p) if h is not None else '-'
            print(f"    Q = {lab:16s} c = {str(c):6s} first residue-only element: {hs}")
        sys.stdout.flush()
