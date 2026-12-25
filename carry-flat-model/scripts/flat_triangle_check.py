"""Single carry mod 8 vs zero-curvature models.
E uniform mod b^3. Family: Z_{k,t} = floor((E+t)/b^k) mod b^(3-k), k=1,2, t mod b^k.
(1) b=2: the carry pair Z=Z_{1,0}, Z'=Z_{1,1} are joins of independent top bits:
    Z = (X0, X2), Z' = (X1, X3), X_t = Z_{2,t}. List the forced entries and the bound
    s(Z,Z') = sum of four bit pairings <= 4 I(bit;bit) = 3 log2 3 - 4 < 1 in any Hilbert model.
(2) every base: which independent pairs in the family have their join in the family (forced linear relations)?
(3) b=3,5: MI matrix of the family is PSD (so flat values incl. the carry pair are Hilbert-consistent)."""
import itertools, math, numpy as np
def H(counts):
    n = sum(counts); return -sum(c/n*math.log2(c/n) for c in counts if c)
def ent(vals):
    from collections import Counter; return H(list(Counter(vals).values()))
def fam(b, n=3):
    N = b**n; out = {}
    for k in range(1, n):
        for t in range(b**k):
            out[(k, t)] = tuple(((e + t)//b**k) % b**(n-k) for e in range(N))
    return out
def MI(x, y): return ent(x) + ent(y) - ent(list(zip(x, y)))
def same_partition(x, y): return ent(x) == ent(y) == ent(list(zip(x, y)))
for b in (2, 3, 5):
    F = fam(b); keys = list(F)
    # dedupe identical partitions
    reps = []
    for k in keys:
        if not any(same_partition(F[k], F[r]) for r in reps): reps.append(k)
    M = np.array([[MI(F[a], F[c]) for c in reps] for a in reps])
    ev = np.linalg.eigvalsh(M)
    joins = []
    for a, c in itertools.combinations(reps, 2):
        if abs(MI(F[a], F[c])) < 1e-12:
            pair = list(zip(F[a], F[c]))
            for d in reps:
                if same_partition(pair, F[d]): joins.append((a, c, d))
    print(f"b={b}: {len(reps)} distinct variables {reps}")
    print(f"   min eigenvalue of MI matrix (bits) = {ev[0]:.6f}; independent pairs whose join is in the family: {joins}")
    if b == 2:
        X = {t: F[(2, t)] for t in range(4)}
        print("   bit pairings I(X_t;X_u):", {(t, u): round(MI(X[t], X[u]), 6) for t in range(4) for u in range(t+1, 4)})
        Z, Zp = F[(1, 0)], F[(1, 1)]
        print("   I(Z;Z') =", MI(Z, Zp), " H(Z)=", ent(Z), " I(Z;X0)=", MI(Z, X[0]), " I(Z;X2)=", MI(Z, X[2]), " I(Z';X1)=", MI(Zp, X[1]), " I(Z';X3)=", MI(Zp, X[3]))
        c = MI(X[0], X[1]); print(f"   Hilbert bound: s(Z,Z') = sum of 4 bit pairings <= 4*{c:.6f} = {4*c:.6f} = 3 log2 3 - 4 = {3*math.log2(3)-4:.6f} < 1 = I(Z;Z')")
        print(f"   lower band L = 2/3 needs bit pairings >= 1/6 = {1/6:.4f}; bit band lower end = {(1-(1-c))/(1+(1-c)):.6f}")
    else:
        # carry pair at base b: is it a join of independent top digits?  no independent pairs at all -> no forced linear relations
        Z, Zp = F[(1, 0)], F[(1, 1)]
        print(f"   carry pair at base {b}: I(Z;Z') = {MI(Z, Zp):.6f} bits, H = {ent(Z):.4f}")
