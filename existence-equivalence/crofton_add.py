# Is the Crofton functional (average over lines of log flattening rank) a TensorValuation?
# Test the `add` axiom: val(S+T) <= max(val S, val T) + val(GHZ_2 on all legs).
# Crofton(T, y) = (1/2) * sum over bipartitions A|B cut by lines of mu(A|B) * log rank(T flattened A|B),
# normalised so that d(p,q) = |p-q| (lines meeting a segment have measure 2|pq|).
import itertools, math
import numpy as np

def tri_measures(P):
    p, q, r = P
    d = lambda a, b: math.dist(a, b)
    # lines separating one vertex from the other two
    return {0: d(p, q) + d(p, r) - d(q, r), 1: d(q, p) + d(q, r) - d(p, r), 2: d(r, p) + d(r, q) - d(p, q)}

def flat_rank(T, A):
    legs = list(range(T.ndim)); B = [l for l in legs if l not in A]
    M = np.transpose(T, A + B).reshape(int(np.prod([T.shape[a] for a in A])), -1)
    return np.linalg.matrix_rank(M)

def crofton3(T, P):
    mu = tri_measures(P)
    return 0.5 * sum(mu[v] * math.log(flat_rank(T, [v])) for v in range(3) if flat_rank(T, [v]) > 0)

def blocks(N):
    # labels 0..2N-1 per leg; block 0 = 0..N-1, block 1 = N..2N-1
    S = np.zeros((2*N,)*3); T = np.zeros((2*N,)*3)
    for i in range(N):
        S[i, i, 0] = 1          # I_N on legs p,q ; leg r pinned to label 0 (block 0)
        T[N, N+i, N+i] = 1      # I_N on legs q,r ; leg p pinned to label N (block 1)
    return S, T

def ghz(n, k=2):
    G = np.zeros((k,)*n)
    for i in range(k): G[(i,)*n] = 1
    return G

for name, P in [("equilateral", [(0, 0), (1, 0), (0.5, math.sqrt(3)/2)]),
                ("right isoceles", [(0, 0), (1, 0), (0, 1)]),
                ("thin", [(0, 0), (1, 0), (0.5, 0.1)])]:
    for N in [2, 3, 4, 8, 16]:
        S, T = blocks(N)
        lhs = crofton3(S + T, P)
        rhs = max(crofton3(S, P), crofton3(T, P)) + crofton3(ghz(3), P)
        print(f"{name:15s} N={N:2d}  Crofton(S+T)={lhs:.4f}  max+GHZ={rhs:.4f}  add axiom {'FAILS' if lhs > rhs + 1e-9 else 'ok'}")

# Sanity: GHZ value equals log2 * half-perimeter (release theorem vleftIdentity holds for every flat)
P = [(0, 0), (1, 0), (0.5, math.sqrt(3)/2)]
print("Crofton(GHZ_3)/log2 =", crofton3(ghz(3), P) / math.log(2), " half-perimeter =", 1.5)
