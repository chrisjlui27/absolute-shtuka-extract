"""Positivity of the orbit-average matrix C0 (pairing-mi-clause memo, sec. 5.7), with a proof certificate.
C0[k,l] = (n-max)L - b^-|k-l| tau_min,  L = log2 b,  tau_k = b^-k sum_{d<b^k} h(d/b^k)  (bits), k,l = 0..n-1.
Reduction (proved in the memo of this folder):
  Schur on index 0, then Loewner inversion:  C0 > 0  <=>  Q_m(x) = L*sum_{k=1}^m (x_k - x_{k-1}/b)^2 / w_k - sum_{k=1}^{m+1} (x_k-x_{k-1})^2 > 0,
  m = n-1, x_0 = x_{m+1} = 0, w_k = tau_k - tau_{k-1}/b^2.
  LDL of Q_m: psi_1 = lam_1 - 1, psi_k = lam_k - 1 - (rho lam_k - 1)^2/(rho^2 lam_k - 1 + psi_{k-1}), lam_k = L/w_k, rho = 1/b;
  interior pivots psi_k + rho^2 lam_{k+1} - 1, last pivot psi_m - 1.  So C0(n) > 0 for every n  <=>  psi_k > 1 for all k >= 1."""
import numpy as np, math
from mpmath import mp, mpf, log, quad
mp.dps = 30
def h(x):
    x = mpf(x)
    return mpf(0) if x <= 0 or x >= 1 else -(x*log(x, 2) + (1-x)*log(1-x, 2))
TAU_INF = 1/(2*log(2))
def tau(b, k):
    N = b**k
    if N > 3*10**6:  # Euler-Maclaurin is not needed: only used for psi tables, report the limit instead
        return None
    xs = np.arange(1, N)/N
    v = -(xs*np.log2(xs) + (1-xs)*np.log2(1-xs))
    return mpf(float(v.sum()))/N
def C0(b, n):
    L = math.log2(b); t = [float(tau(b, k)) for k in range(n)]
    return np.array([[(n-max(k, l))*L - b**(-abs(k-l))*t[min(k, l)] for l in range(n)] for k in range(n)])
def psis(b, K):
    L = log(b, 2); rho = mpf(1)/b; out = []; tp = mpf(0)
    for k in range(1, K+1):
        tk = tau(b, k)
        if tk is None: break
        lam = L/(tk - tp/b**2)
        psi = lam - 1 if k == 1 else lam - 1 - (rho*lam-1)**2/(rho**2*lam - 1 + out[-1])
        out.append(psi); tp = tk
    return out
print("(0) tau_inf = 1/(2 ln 2) =", mp.nstr(TAU_INF, 10), " check by quadrature:", mp.nstr(quad(h, [0, 0.5, 1]), 10))
print("(1) reduction check: signature of C0(n) vs signs of the pivots (1 for index 0, interior, last)")
for b in (2, 3, 4, 5, 7):
    for n in (2, 3, 5, 8):
        if b**(n-1) > 3e6: continue
        ev = np.linalg.eigvalsh(C0(b, n)); ps = psis(b, n-1)
        L = math.log2(b); piv = [n*L]
        for k in range(1, n-1):
            piv.append(float(ps[k-1] + (L/float(tau(b, k+1) - tau(b, k)/b**2))/b**2 - 1))
        piv.append(float(ps[-1] - 1))
        print(f"  b={b} n={n}: #neg eigenvalues {int((ev < -1e-12).sum())}, #neg pivots {sum(p < 0 for p in piv)}, det/prod(pivots*scale) sign agree: {np.sign(np.linalg.det(C0(b, n))) == np.sign(np.prod(piv))}")
print("(2) psi_k tables (C0(n) > 0 for all n <=> all psi_k > 1)")
for b in (2, 3, 4, 5, 6, 7, 10, 100):
    ps = psis(b, 24)
    print(f"  b={b:3d}: " + " ".join(mp.nstr(p, 5) for p in ps[:10]) + ("  ...  " + mp.nstr(ps[-1], 6) + f" (k={len(ps)})" if len(ps) > 10 else ""))
print("(3) proof certificate")
rho = lambda b: mpf(1)/b
for b in (3, 4):
    L = log(b, 2); t1 = tau(b, 1); wstar = TAU_INF - t1/b**2; lamstar = L/wstar
    print(f"  b={b} (gamma=1): psi_1 = L/tau_1 - 1 = {mp.nstr(L/t1-1, 6)} >= 1;  lam* = L/(tau_inf - tau_1/b^2) = {mp.nstr(lamstar, 6)} >= b^2/(2(b-1)) = {mp.nstr(mpf(b*b)/(2*(b-1)), 6)}"
          f"  -> F_1(lam*) = 2b-1-b^2/lam* = {mp.nstr(2*b-1-b*b/lamstar, 6)} >= 1")
for b in range(5, 9):
    L = log(b, 2); mu = L/TAU_INF; r = rho(b)
    print(f"  b={b} (gamma=mu-2): mu = L/tau_inf = {mp.nstr(mu, 5)} (>= 3), (1-mu rho)^2 = {mp.nstr((1-mu*r)**2, 4)} <= mu(1+rho^2)-3 = {mp.nstr(mu*(1+r*r)-3, 4)}")
print("  b>=8: mu >= 3/tau_inf*... = log2(8)*2ln2 =", mp.nstr(3*2*log(2), 5), ">= 4, so mu(1+rho^2)-3 >= 1 >= (1-mu rho)^2 since 0 <= mu rho <= 2")
print("(4) base 2: psi_2 < 1 and psi_k <= 0.95 for all k >= 2 (upper induction), interior pivots > 0 (lower induction)")
L = mpf(1); r = mpf(1)/2; ps = psis(2, 22)
print("  psi_2 =", mp.nstr(ps[1], 8), " -> last pivot at n=3:", mp.nstr(ps[1]-1, 6))
t3 = tau(2, 3); Lam = 1/(t3 - TAU_INF/4); c = mpf('0.95')
G = Lam - 1 - (r*Lam-1)**2/(r*r*Lam - 1 + c)
print("  Lam = max lam_k (k>=3) <= 1/(tau_3 - tau_inf/4) =", mp.nstr(Lam, 6), "; G(Lam, 0.95) =", mp.nstr(G, 6), "<= 0.95")
t2 = tau(2, 2); lmin3 = 1/(TAU_INF - t2/4); lo = mpf('0.7')
Glo = lmin3 - 1 - (r*lmin3-1)**2/(r*r*lmin3 - 1 + lo)
print("  k>=3: lam_k >= 1/(tau_inf - tau_2/4) =", mp.nstr(lmin3, 6), "; lower induction psi >= 0.7 (psi_2 =", mp.nstr(ps[1], 4), "): F(lam_min, 0.7) =", mp.nstr(Glo, 6), ">= 0.7")
print("  interior pivots psi_k + lam_{k+1}/4 - 1 >= 0.7 + (1/tau_inf)/4 - 1 =", mp.nstr(lo + 1/(4*TAU_INF) - 1, 5), "> 0 (k=1: lam_2/4 > 0)  -> exactly one negative eigenvalue for every n >= 3")
print("  min psi_k over k=2..22:", mp.nstr(min(ps[1:]), 6), " max:", mp.nstr(max(ps[1:]), 6))
print("(5) the carry budget: tau_1 / log2 b  (gamma=1 base case needs <= 1/2)")
for b in (2, 3, 4, 5, 7, 11, 101):
    print(f"  b={b}: {mp.nstr(tau(b,1)/log(b,2), 5)}")
