"""Pointwise vs level-integrated threshold rounding for lattice and Gaussian laws.
Run: python3 -I tests.py  (numpy, scipy)."""
import numpy as np
from scipy.stats import binom, norm

def tail_lattice(n):
    # X = (Binomial(n,1/2) - n/2) / sqrt(n/4): centred, variance 1, atoms of mass ~ 1/sqrt(2 pi n/4)
    k = np.arange(n + 1); x = (k - n / 2) / np.sqrt(n / 4); w = binom.pmf(k, n, 0.5)
    return x, w

def rank(x, w, b):  # dim of the step {X >= b}
    return w[x >= b].sum()

print("T1  pointwise gap sup_b |rank(b) - rank(b+delta)|  (the quantity stepLevelLam bounds)")
x, w = tail_lattice(100)
grid = np.linspace(-4, 4, 40001)
for d in [1e-1, 1e-2, 1e-3, 1e-4]:
    lat = max(abs(rank(x, w, b) - rank(x, w, b + d)) for b in np.concatenate([x, x - d / 2]))
    gau = max(abs(norm.sf(b) - norm.sf(b + d)) for b in grid)
    print(f"  delta={d:7.0e}  lattice {lat:.4f}   gaussian {gau:.6f}   bound delta/sqrt(2pi) {d/np.sqrt(2*np.pi):.6f}")

print("T2  level-integrated gap  int_b (rank(b) - rank(b+delta)) db  -- law-free, equals delta")
for d in [1e-1, 1e-2, 1e-3]:
    # exact: sum_i w_i * |{b : b <= x_i < b + delta}| = sum_i w_i * delta
    lat = sum(wi * d for wi in w)
    bs = np.linspace(-8, 8, 1600001); db = bs[1] - bs[0]
    num = sum((norm.sf(bs) - norm.sf(bs + d))) * db
    print(f"  delta={d:6.0e}  lattice {lat:.6f}   gaussian (numeric) {num:.6f}")

print("T3  distance -> rank: Kolmogorov gap vs level-integrated gap vs L2 distance under a coupling")
rng = np.random.default_rng(0)
for n in [100, 10000]:
    x, w = tail_lattice(n)
    for eps in [1e-1, 1e-2]:
        y = x + eps   # coupling Y = X + eps: L2 distance eps
        kol = max(abs(rank(x, w, b) - rank(y, w, b)) for b in np.concatenate([x, y]))
        integ = sum(wi * eps for wi in w)          # int_b |rank_X(b) - rank_Y(b)| db = E|X-Y| = eps
        print(f"  n={n:5d} eps={eps:5.0e}  Kolmogorov {kol:.4f}  integrated {integ:.4f}  L2 {eps:.4f}")

print("T4  Paley-Zygmund step (Sernau OneDigit): P(w < -2^-27) >= 2^-46 for centred, unit, thin-tailed laws")
for name, (x, w) in {"rademacher": (np.array([-1., 1.]), np.array([.5, .5])),
                     "binomial100": tail_lattice(100),
                     "3-point": (np.array([-np.sqrt(2), 0, np.sqrt(2)]), np.array([.25, .5, .25]))}.items():
    assert abs((w * x).sum()) < 1e-12 and abs((w * x * x).sum() - 1) < 1e-9
    p = w[x < -2.0**-27].sum()
    print(f"  {name:12s} P = {p:.4f}  >= 2^-46 : {p >= 2.0**-46}")

print("T5  Maxwell check: X ~ (X+X')/sqrt2 under CONVOLUTION forces Gaussian; iterate from Rademacher")
v = np.array([-1., 1.]); p = np.array([.5, .5])
for k in range(1, 7):
    # law of (X+X')/sqrt2 with X, X' independent copies
    vv = (v[:, None] + v[None, :]).ravel() / np.sqrt(2); pp = (p[:, None] * p[None, :]).ravel()
    u, inv = np.unique(np.round(vv, 12), return_inverse=True); q = np.bincount(inv, pp)
    v, p = u, q
    atom = p.max(); kol = max(abs(p[v >= b].sum() - norm.sf(b)) for b in v)
    print(f"  k={k}: atoms {len(v):3d}, largest atom {atom:.4f}, Kolmogorov distance to N(0,1) {kol:.4f}")
