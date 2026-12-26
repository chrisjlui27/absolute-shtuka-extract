# Lower bound map Lambda for D2: kills Tan(D2), rank-one -> rank<=1 in each class copy, Lambda(E2) = ?
import numpy as np, itertools
from d2gen import *
from ksets import KP
from collections import defaultdict
n=46
bits=lambda v,m:[s for s in range(m) if v>>s&1]
fv=[bits(c,n) for a,b,c in Q]
# classes: H as frozenset of 3-tuples; functional h* with kernel H
def hstar(H):
    for h in itertools.product([0,1],repeat=3):
        if any(h) and all(sum(x*y for x,y in zip(h,v))%2==0 for v in H): return np.array(h)
def build_H(killR=True):
    Hs=[];cls=[]
    for j in range(n):
        if killR and j in R: cls.append(-1); continue
        H=KP[j]
        if H not in Hs: Hs.append(H)
        cls.append(Hs.index(H))
    return Hs,cls,[hstar(H) for H in Hs]
Hs,cls,hs=build_H()
# precompute coords of unit vectors of U
UC=[coords(np.eye(49,dtype=np.uint8)[u]) for u in range(49)]
def lam_entries(entries):
    """entries: iterable of (s,s2,t,t2,i,j) V2 coordinates (AA=(s,s2),BB=(t,t2),CC=(i,j)); returns dict copy->46x46 matrix"""
    out=np.zeros((len(Hs),n,n),np.uint8)
    for (s,s2,t,t2,i,j) in entries:
        c=cls[j]
        if c<0: continue
        u=UC[s*7+t]; u2=UC[s2*7+t2]
        val=int(hs[c]@u2[46:])%2
        if val: out[c,:,i]^=u[:46]
    return out
def term_entries(a1,b1,c1,a2,b2,c2):
    return [(s,s2,t,t2,i,j) for s in bits(a1,7) for s2 in bits(a2,7) for t in bits(b1,7) for t2 in bits(b2,7) for i in bits(c1,n) for j in bits(c2,n)]
if __name__=="__main__":
    # true carry of D2
    cnt=defaultdict(int)
    terms=[]
    for i in range(n):
        for j in range(n):
            terms.append((P[i],P[j])); terms.append((Q[i],Q[j]))
    for (x,y) in terms:
        for e in term_entries(x[0],x[1],x[2],y[0],y[1],y[2]): cnt[e]+=1
    assert all(v%2==0 for v in cnt.values())
    E=[e for e,v in cnt.items() if (v//2)%2]
    print("true E2 weight",len(E))
    L=lam_entries(E)
    from base import rk
    print("Lambda(E2) ranks per class:",[rk(L[c]) for c in range(len(Hs))])
    # check tangents: for each term, A/B/C tangent generators
    bad=0
    for (x,y) in terms:
        a1,b1,c1=x;a2,b2,c2=y
        gens=[]
        for s in range(7):
            for s2 in range(7):
                gens.append(term_entries(1<<s,b1,c1,1<<s2,b2,c2))
                gens.append(term_entries(a1,1<<s,c1,a2,1<<s2,c2))
        for i in range(n):
            for j in range(n):
                gens.append(term_entries(a1,b1,1<<i,a2,b2,1<<j))
        for g in gens:
            if lam_entries(g).any(): bad+=1
    print("tangent generators not killed:",bad)
    np.save('lamE.npy',L)
