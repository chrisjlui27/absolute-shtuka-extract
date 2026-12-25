"""Exhaustive check of the hypotheses of MuxReduction.mux_squeeze / mux_le_of_bottom on E uniform mod 8.
A variable is a partition of the 8 outcomes (a label tuple). Two pairs (P,Q), (P',Q') have equal
pairing in every entropy cone when an outcome permutation carries one to the other (LocalPerm
equivariance), up to swapping the two legs (the pairing is symmetric)."""
from itertools import permutations, product
from math import log2
from collections import Counter
O = range(8)
PERMS = list(permutations(O))
def canon(P):
    m = {}; return tuple(m.setdefault(x, len(m)) for x in P)
def _pk(P, Q):
    return min((canon([P[s[i]] for i in O]), canon([Q[s[i]] for i in O])) for s in PERMS)
from functools import lru_cache
pairkey = lru_cache(maxsize=None)(lambda P, Q: _pk(P, Q))
def iso(A, B):
    A = tuple(map(canon, A)); B = tuple(map(canon, B))
    return pairkey(*A) in (pairkey(*B), pairkey(B[1], B[0]))
def H(P): return -sum(c/8*log2(c/8) for c in Counter(P).values())
def join(*Ps): return canon(list(zip(*Ps)))
def indep(P, Q): return abs(H(P) + H(Q) - H(join(P, Q))) < 1e-12
def coarser(P, Q):  # P is a function of Q
    return all(P[i] == P[j] for i in O for j in O if Q[i] == Q[j])

Z  = canon([e // 2 for e in O]); Zp = canon([((e + 1) % 8) // 2 for e in O])
e2 = canon([e // 4 for e in O]); e1 = canon([(e // 2) % 2 for e in O])
x12 = canon([a ^ b for a, b in zip(e2, e1)])
# MUX pair: c1, c2, c3 fair independent bits, m = c2 if c1 = 0 else c3, against (c1, c2).
c = lambda k: [(e >> k) & 1 for e in O]
mux = canon([(b if a == 0 else d) for a, b, d in zip(c(0), c(1), c(2))])
MUX = (mux, join(c(0), c(1)))
out = []
def say(s): print(s); out.append(s)
say(f"H(Z)={H(Z)}, H(Z')={H(Zp)}, I(Z;Z')={H(Z)+H(Zp)-H(join(Z,Zp))}")
say(f"I(MUX pair) = {H(MUX[0])+H(MUX[1])-H(join(*MUX))}")
# split: Z = (e2, e1+e2), independent halves, each half against Z' is a MUX pair
assert join(e2, x12) == Z and indep(e2, x12)
assert iso((e2, Zp), MUX) and iso((x12, Zp), MUX)
say("split: Z = (e2, e1 xor e2), independent; (e2,Z') and (e1 xor e2,Z') both MUX pairs: OK")
# bottom lemma needs <I(e2), I(Z')> = q: same as above. ||I(e2)||^2 = 1 bit = <I(e2), I(E)>.
# frame: three independent fair bits generating E, matchings (ci,cj); one matching ~ (Z,Z'),
# two ~ the {2,1,1} pair T = ((c1,c2),(c1,m)).
T = (join(c(0), c(1)), join(c(0), mux))
bits = [canon(list(v)) for v in product([0, 1], repeat=8) if sum(v) == 4 and v[0] == 0]
frames = []
for a in range(len(bits)):
    for b in range(a + 1, len(bits)):
        for d in range(b + 1, len(bits)):
            f = (bits[a], bits[b], bits[d])
            if len(set(join(*f))) != 8: continue
            ms = [join(f[1], f[2]), join(f[0], f[2]), join(f[0], f[1])]
            ks = ['carry' if iso((m, Zp), (Z, Zp)) else 'T' if iso((m, Zp), T) else '-' for m in ms]
            if sorted(ks) == ['T', 'T', 'carry']: frames.append((f, ks))
say(f"frames with matchings of types (carry, T, T) against Z': {len(frames)}")
f, ks = frames[0]; say(f"example frame bits: {f}, types {ks}")
# {2,1,1} pair T = (Z'', m2) splits m2 = (c, d): c function of Z'', independent fair bits,
# (d, Z'') a MUX pair; then <I(Z''), I(c)> = H(c) = 1 bit.
c1, m = c(0), mux
assert join(c1, m) == T[1] and indep(canon(c1), m) and coarser(canon(c1), T[0]) and iso((m, T[0]), MUX)
say("{2,1,1} split: (c1,m) = I(c1) + I(m), c1 a function of the other leg, (m, other leg) MUX: OK")
open('/home/user/work3/witnesses.out', 'w').write("\n".join(out) + "\n")
