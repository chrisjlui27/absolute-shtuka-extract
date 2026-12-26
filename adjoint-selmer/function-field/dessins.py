# function-field pass: exact parabolic cohomology H^1_par(C, j_* Ad) for Frey/Legendre families pulled back
# along Belyi maps lambda: C -> X(2) = P^1 - {0,1,oo} given by a transitive pair of permutations (sigma0, sigma1).
# By Shapiro/projection formula, H^1_par(C - S, Ad) = H^1_par(F_2, Sym^2(rho) (x) Q[sheets]),
# rho(x) = [[1,2],[0,1]], rho(y) = [[1,0],[-2,1]] (Gamma(2), monodromy of the Legendre local system).
# Parabolic: z(x) in Im(X-1), z(y) in Im(Y-1), z(xy) = z(x) + X z(y) in Im(XY-1); modulo coboundaries.
# Prediction (Euler characteristic, unipotent local monodromy, invariants 1 per cusp): dim = 6g - 6 + 2s,
# with s = #cycles of sigma0, sigma1, sigma_oo, 2g-2 = n - s. Belyi => Mason/Szpiro equality: n = 2g-2+s,
# so h30 = n+g-1 and h21 = 0 should give dim = 2 h30.
import random, sys
import sympy as sp

def sym2(M):
    a, b, c, d = M[0, 0], M[0, 1], M[1, 0], M[1, 1]
    # basis e1^2, e1 e2, e2^2 ; M e1 = a e1 + c e2, M e2 = b e1 + d e2
    return sp.Matrix([[a*a, a*b, b*b], [2*a*c, a*d + b*c, 2*b*d], [c*c, c*d, d*d]])

A = sp.Matrix([[1, 2], [0, 1]]); B = sp.Matrix([[1, 0], [-2, 1]])
SA, SB = sym2(A), sym2(B)

def perm_matrix(sig):
    n = len(sig); P = sp.zeros(n, n)
    for i, j in enumerate(sig): P[j, i] = 1
    return P

def cycles(sig):
    seen, cnt = set(), 0
    for i in range(len(sig)):
        if i not in seen:
            cnt += 1; j = i
            while j not in seen:
                seen.add(j); j = sig[j]
    return cnt

def transitive(s0, s1):
    n = len(s0); seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in (s0[i], s1[i]):
            if j not in seen: seen.add(j); st.append(j)
    return len(seen) == n

def colspace(M):
    return M.columnspace()

def dim_par(s0, s1):
    n = len(s0)
    X = sp.kronecker_product(perm_matrix(s0), SA)
    Y = sp.kronecker_product(perm_matrix(s1), SB)
    XY = X*Y
    N = 3*n; I = sp.eye(N)
    IX = (X - I); IY = (Y - I); IXY = (XY - I)
    # parametrise z(x) = IX u, z(y) = IY v ; condition: IX u + X IY v in Im(IXY)  <=> exists w: IX u + X IY v - IXY w = 0
    Mbig = IX.row_join(X*IY).row_join(-IXY)
    ker = Mbig.nullspace()
    # dimension of the space of (z(x), z(y)) pairs = rank of the projection of ker to (IX u, IY v)
    if not ker:
        return -N
    K = sp.Matrix.hstack(*ker)
    proj = sp.Matrix.vstack(IX*K[:N, :], IY*K[N:2*N, :])
    zdim = proj.rank()
    # coboundaries: ((X-1)w, (Y-1)w); invariants of the group in the induced module
    cob = sp.Matrix.vstack(IX, IY).rank()
    return zdim - cob

def compose(p, q):  # first p then q
    return [q[p[i]] for i in range(len(p))]

def inverse(p):
    r = [0]*len(p)
    for i, j in enumerate(p): r[j] = i
    return r

def run(s0, s1, label):
    n = len(s0)
    soo = inverse(compose(s0, s1))
    c0, c1, coo = cycles(s0), cycles(s1), cycles(soo)
    s = c0 + c1 + coo
    twog = n - s + 2
    g = twog // 2
    pred = 6*g - 6 + 2*s
    got = dim_par(s0, s1)
    h30 = n + g - 1
    h21 = 2*g - 2 + s - n
    print(f"{label:28s} n={n:2d} g={g} s={s:2d} dim_par={got:3d} pred(6g-6+2s)={pred:3d} 2*h30={2*h30:3d} h21={h21} {'OK' if got == pred == 2*h30 else 'MISMATCH'}")
    return got == pred == 2*h30

ok = True
# Legendre itself and cyclic covers t -> t^n (sigma0 = n-cycle, sigma1 = id)
ok &= run([0], [0], "Legendre X(2)")
for m in range(2, 7):
    ok &= run([(i + 1) % m for i in range(m)], list(range(m)), f"cyclic t^{m}")
random.seed(1)
cnt = 0
while cnt < 30:
    m = random.randint(2, 6)
    s0 = list(range(m)); random.shuffle(s0)
    s1 = list(range(m)); random.shuffle(s1)
    if not transitive(s0, s1):
        continue
    cnt += 1
    ok &= run(s0, s1, f"random dessin #{cnt}")
print("ALL OK" if ok else "SOME MISMATCH")
