# The Lean no-go tensor: S = [z_p = z_q] (leg r free), T = [z_q = z_r] (leg p free), labels Fin N on each leg.
# Every flat (indeed every TensorValuation with d = dist) has, by the `add` axiom and two exact values,
#   F(S+T) <= max(|pq|,|qr|) log N + (|pq|+|qr|) log 2.
# The Crofton functional for collinear p,q,r (q between) is (|pq|) log rank(p|qr) + (|qr|) log rank(pq|r).
import math, numpy as np
def rk(T, A):
    B = [l for l in range(T.ndim) if l not in A]
    return np.linalg.matrix_rank(np.transpose(T, A + B).reshape(int(np.prod([T.shape[a] for a in A])), -1))
for N in [2, 3, 4, 8, 16]:
    I = np.eye(N)
    S = np.einsum('pq,r->pqr', I, np.ones(N)); T = np.einsum('p,qr->pqr', np.ones(N), I)
    U = S + T
    r1, r2 = rk(U, [0]), rk(U, [2])
    for (a, b) in [(1, 1), (1, 0.5)]:
        crof = a * math.log(r1) + b * math.log(r2)
        bound = max(a, b) * math.log(N) + (a + b) * math.log(2)
        print(f"N={N:2d} |pq|={a} |qr|={b}: ranks p|qr={r1}, pq|r={r2}; Crofton={crof:.4f}  flat bound={bound:.4f}  {'Crofton exceeds every flat' if crof > bound + 1e-12 else 'no contradiction'}")
