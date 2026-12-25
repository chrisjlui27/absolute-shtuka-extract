"""Explicit Gaussian process realising the carry-family pairing (flat model of the translation part), and the low-digit obstruction.
Index set: (k, t), 0 <= k < n, t in Z/b^k;  Z_{k,t} = floor((E+t)/b^k), E uniform mod b^n.
Target kernel K((k,t),(l,u)) = I(Z_{k,t}; Z_{l,u}) = (n-max)L - b^-|k-l| h(frac((u-t)/b^min))   (memo sec. 5.7, closed form).
Model:  X_{k,t} = xi0_k + sum_{phi != 0, b^k phi in Z} e(-phi t) b^-k W_phi(g_phi(k)),
  xi0 ~ N(0, C0) at frequency 0,  W_phi independent complex Brownian motions (W_-phi = conj W_phi),
  g_phi(k) = -b^k sum_{d<b^k} h(d/b^k) e(-phi d)  (>= 0, nondecreasing in k: memo's concavity lemma).
  xi0: xi0_0 = sqrt(nL) N, xi0_k = ((n-k)/n) xi0_0 + R_k, and  sqrt(L)*bridge(n-k) = b^-k W(b^{2k} tau_k) + R_k  in law, R independent of W.
This script builds the model covariance analytically and compares it with K; then prints the remainder covariance S = L*G - B'."""
import numpy as np, math
def h(x):
    x = np.mod(x, 1.0); out = np.zeros_like(x, dtype=float); m = (x > 1e-12) & (x < 1-1e-12)
    out[m] = -(x[m]*np.log2(x[m]) + (1-x[m])*np.log2(1-x[m])); return out
def tau(b, k): return h(np.arange(b**k)/b**k).mean()
def K(b, n):
    idx = [(k, t) for k in range(n) for t in range(b**k)]
    M = np.empty((len(idx),)*2)
    for i, (k, t) in enumerate(idx):
        for j, (l, u) in enumerate(idx):
            lo, hi = min(k, l), max(k, l)
            M[i, j] = (n-hi)*math.log2(b) - b**(lo-hi)*h(np.array([(u-t)/b**lo]))[0]
    return idx, M
def model(b, n):
    L = math.log2(b); idx = [(k, t) for k in range(n) for t in range(b**k)]
    C0 = np.array([[(n-max(k, l))*L - b**(-abs(k-l))*tau(b, min(k, l)) for l in range(n)] for k in range(n)])
    def g(phi, k):
        d = np.arange(b**k); return -(b**k)*(h(d/b**k)*np.exp(-2j*np.pi*phi*d)).sum()
    M = np.zeros((len(idx),)*2, dtype=complex)
    for i, (k, t) in enumerate(idx):
        for j, (l, u) in enumerate(idx):
            m = min(k, l); val = C0[k, l]
            for a in range(1, b**m):           # phi = a / b^m, all nonzero frequencies visible at level m
                phi = a/b**m
                val += np.exp(2j*np.pi*phi*(u-t))*b**(-k-l)*g(phi, m)
            M[i, j] = val
    return M, C0
for b, n in ((3, 3), (5, 2), (3, 4), (2, 3)):
    idx, Kt = K(b, n); M, C0 = model(b, n)
    print(f"b={b} n={n}: {len(idx)} variables; max |model - K| = {np.abs(M - Kt).max():.2e}; min eig K = {np.linalg.eigvalsh(Kt).min(): .4f}; min eig C0 = {np.linalg.eigvalsh(C0).min(): .4f}")
print("remainder S = L*G - B' (k = 1..n-1): bridge kernel minus carry kernel")
for b, n in ((3, 4), (3, 8), (2, 4)):
    L = math.log2(b); ks = range(1, n)
    G = np.array([[min(n-k, n-l) - (n-k)*(n-l)/n for l in ks] for k in ks])
    B = np.array([[b**(-abs(k-l))*tau(b, min(k, l)) for l in ks] for k in ks])
    print(f"  b={b} n={n}: eig(S) =", np.round(np.linalg.eigvalsh(L*G - B), 4))
print("low digits: D = E mod b^k, Z = Z_{k,0}, Z' = Z_{k,t}.  I(D;Z)=I(D;Z')=0, H(D)+H(Z)=H(E)=I(E;Z)+I(E;D) forces x_E = x_D + x_Z = x_D + x_Z'")
for b, n, k, t in ((3, 2, 1, 1), (5, 2, 1, 2), (7, 3, 1, 3), (2, 3, 1, 1)):
    N = b**n; E = np.arange(N)
    def ent(*vs):
        keys = np.stack(vs, 1); _, c = np.unique(keys, axis=0, return_counts=True); p = c/N; return -(p*np.log2(p)).sum()
    def I(a, c): return ent(a) + ent(c) - ent(a, c)
    V = {'D': E % b**k, 'Z': E//b**k, "Z'": ((E+t) % N)//b**k, 'E': E}
    names = list(V); G = np.array([[I(V[x], V[y]) for y in names] for x in names])
    print(f"  b={b} n={n} k={k} t={t}: Gram over {names} min eig = {np.linalg.eigvalsh(G).min(): .4f};  I(Z;Z') = {G[1,2]:.4f} < H(Z) = {G[1,1]:.4f}")
