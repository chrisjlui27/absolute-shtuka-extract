"""Witt-translation derivatives vs jet (Hasse) derivatives on polynomials in digit coordinates.
Model of the Lean objects: D p K I Q = coefficient of y^I in Q(x + y), where + is Witt addition
(Lean: WittCoordinatePolynomials.D via isRelPrimeBind) or, for the jet model, coordinatewise addition.
Weights (Lean natDegreeBound): coordinate j of a length-n vector has weight p^(j+1-n)."""
import sympy as sp
from functools import lru_cache

def witt_add_polys(p, n):
    """Witt addition polynomials S_0..S_{n-1} over Z, via ghost components."""
    x = sp.symbols(f'x0:{n}'); y = sp.symbols(f'y0:{n}')
    S = []
    for k in range(n):
        gx = sum(p**i * x[i]**(p**(k-i)) for i in range(k+1))
        gy = sum(p**i * y[i]**(p**(k-i)) for i in range(k+1))
        rest = sum(p**i * S[i]**(p**(k-i)) for i in range(k))
        S.append(sp.expand((gx + gy - rest) / p**k))
    return x, y, S

class Model:
    def __init__(self, p, n, kind):
        self.p, self.n, self.kind = p, n, kind
        self.x, self.y, S = witt_add_polys(p, n)
        if kind == 'jet':
            S = [self.x[i] + self.y[i] for i in range(n)]
        self.S = S
        self.F = sp.GF(p)
    def weight(self, I):  # I = tuple of y-exponents
        return sum(sp.Rational(self.p)**(j+1-self.n) * I[j] for j in range(self.n))
    def D(self, I, Q):
        """coefficient of y^I in Q(S(x,y)), reduced mod p."""
        sub = {self.x[i]: self.S[i] for i in range(self.n)}
        R = sp.Poly(sp.expand(Q.subs(sub, simultaneous=True)), *self.y)
        c = R.coeff_monomial(sp.Mul(*[self.y[j]**I[j] for j in range(self.n)]))
        return sp.Poly(c, *self.x, modulus=self.p).as_expr()
    def E(self, j, Q):
        I = [0]*self.n; I[j] = 1
        return self.D(tuple(I), Q)
