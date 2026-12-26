from d2gen import *
from base import rk
import itertools
# K = U/W, pi(u) = K-coords. K_t = pi(T_{M_t}) for P terms and Q terms
def pi(u): return tuple(coords(u)[46:])
def Kspace(a,b):
    vs=set()
    G=[coords(mat(1<<s,b))[46:] for s in range(7)]+[coords(mat(a,1<<j))[46:] for j in range(7)]
    G=np.array(G)
    sp=set()
    for m in range(1<<len(G)) if False else []: pass
    # span of G in F2^3
    S={(0,0,0)}
    for g in G:
        S|={tuple((np.array(s)+g)%2) for s in S}
    return frozenset(S)
KP=[Kspace(a,b) for a,b,c in P]; KQ=[Kspace(a,b) for a,b,c in Q]
def KAB(a,b):
    SA={(0,0,0)};SB={(0,0,0)}
    for s in range(7):
        g=coords(mat(1<<s,b))[46:]; SA|={tuple((np.array(x)+g)%2) for x in SA}
        g=coords(mat(a,1<<s))[46:]; SB|={tuple((np.array(x)+g)%2) for x in SB}
    return frozenset(SA),frozenset(SB)
if __name__=="__main__":
    from collections import Counter
    print("P K-classes:",Counter(sorted(k) .__repr__() for k in KP))
    print("R idx K:",[sorted(KP[r]) for r in R])
    print("Q new K:",[sorted(KQ[r]) for r in R])
    print("sizes of pi(L^A),pi(L^B):",Counter((len(KAB(a,b)[0]),len(KAB(a,b)[1])) for a,b,c in P))
    print("kappa of xy=(1,1):",pi(mat(1,1)))
