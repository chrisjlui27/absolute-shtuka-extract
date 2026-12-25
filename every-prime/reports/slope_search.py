# Every-prime route, part 1: is the generic-end slope sigma_l(k) bounded?
# sigma = sup over Z_l-bases (independent on each of the 3 legs) of c_B,
# c_B = min E_P v over laws P on supp(T^B) with uniform marginals (LP).
# Compare with tau = [(l+1)(q-1)-(l-1)k] / (2(l-1)q)   (spectral-norm triple, lower bound)
# and the proved upper bound U = tau + 1/(l-1) + (k+1)/(2q).
import sys, random, math
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog

def vl(n, l):
    if n == 0: return None
    v = 0
    while n % l == 0: n //= l; v += 1
    return v

def tau(l, k):
    q = l**k; return Fr((l+1)*(q-1) - (l-1)*k, 2*(l-1)*q)
def upper(l, k):
    q = l**k; return tau(l, k) + Fr(1, l-1) + Fr(k+1, 2*q)

def group_tensor(q):
    T = np.zeros((q, q, q), dtype=object)
    for i in range(q):
        for j in range(q): T[i, j, (i+j) % q] = 1
    return T

def transform(T, A, B, C):
    q = T.shape[0]
    # T'[a,b,c] = sum A[a,i] B[b,j] C[c,l] T[i,j,l]   (exact ints)
    X = np.tensordot(A, T, axes=([1], [0]))            # a,j,l
    X = np.tensordot(B, X, axes=([1], [1]))            # b,a,l
    X = np.transpose(X, (1, 0, 2))
    X = np.tensordot(C, X, axes=([1], [2]))            # c,a,b
    return np.transpose(X, (1, 2, 0))

def cB(T, l):
    q = T.shape[0]
    idx = [(i, j, m) for i in range(q) for j in range(q) for m in range(q) if T[i, j, m] != 0]
    v = np.array([vl(int(T[t]), l) for t in idx], dtype=float)
    S = np.array(idx)
    A = []; b = []
    for leg in range(3):
        for a in range(q - 1):
            A.append((S[:, leg] == a).astype(float)); b.append(1.0/q)
    A.append(np.ones(len(idx))); b.append(1.0)
    r = linprog(v, A_eq=np.array(A), b_eq=np.array(b), bounds=(0, None), method='highs')
    return r.fun if r.status == 0 else float('inf')

def poly_group(coeffs, q):
    r = [0]*q
    for e, a in enumerate(coeffs): r[e % q] += a
    return r
def pmul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def digit_cols(l, k):
    q = l**k; cols = []
    for n in range(q):
        poly = [1]
        for j in range(k):
            a = (n // l**j) % l
            f = [-1] + [0]*(l**j - 1) + [1]
            for _ in range(a): poly = pmul(poly, f)
        cols.append(poly_group(poly, q))
    return cols

def digit_triple(l, k):
    # in the algebra picture: input legs get coordinates of the dual basis, output leg the basis.
    # Restriction with any unimodular matrices is a basis change, so we use: inputs -> P^T (evaluate on basis), output -> P^{-1} scaled.
    import sympy as sp
    q = l**k
    P = sp.Matrix(q, q, lambda r, c: digit_cols(l, k)[c][r])  # columns = basis in group coords
    det = P.det(); assert vl(int(det), l) == 0
    Pinv_adj = (P.adjugate())   # = det * P^{-1}; det is an l-unit so valuations unchanged
    A = np.array(P.T.tolist(), dtype=object)
    C = np.array(Pinv_adj.tolist(), dtype=object)
    return A, A.copy(), C

def rand_elem(q, l, rng):
    E = np.eye(q, dtype=object)
    i, j = rng.sample(range(q), 2)
    E[i, j] = rng.choice([1, -1, l, -l, l*l, 2, 3]) if rng.random() < 0.8 else rng.randint(-l**3, l**3)
    return E

def climb(l, k, steps, seed):
    rng = random.Random(seed)
    q = l**k; T0 = group_tensor(q)
    A, B, C = digit_triple(l, k)
    best = cB(transform(T0, A, B, C), l); start = best
    for s in range(steps):
        leg = rng.randrange(3); E = rand_elem(q, l, rng)
        M = [A, B, C]; M[leg] = E.dot(M[leg])
        val = cB(transform(T0, *M), l)
        if val >= best - 1e-12:
            A, B, C = M; best = val
    return start, best

if __name__ == "__main__":
    for l, k, steps in [(2, 1, 1500), (3, 1, 1500), (2, 2, 1500), (5, 1, 800), (3, 2, 300), (2, 3, 300)]:
        res = [climb(l, k, steps, seed) for seed in range(3)]
        print(f"l={l} k={k}: digit start c={res[0][0]:.4f}; hill-climb (indep. legs, {steps} steps x3) best={max(r[1] for r in res):.4f};"
              f" tau={float(tau(l,k)):.4f} upper U={float(upper(l,k)):.4f}")
        sys.stdout.flush()
    print("tau_l(k) table and limit (l+1)/(2(l-1)):")
    for l in [2, 3, 5, 7, 11]:
        print(l, [str(tau(l, k)) for k in range(1, 7)], float(Fr(l+1, 2*(l-1))))
