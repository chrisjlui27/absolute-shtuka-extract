import json, numpy as np, itertools
from run_cost import carry, tangent_gens, rank1
from gf2 import Basis, annihilator, dot
T=[tuple(t) for t in json.load(open("D1terms.json"))["terms"]]
d=(7,7,46); D=7*7*46
B=Basis()
for g in tangent_gens(T,d): B.add(g)
ann=annihilator(B,D); E=carry(T,d)
tv=np.array([dot(p,E) for p in ann],np.uint8)
print("codim",len(ann),"cert values",tv.sum())
# phi as arrays (44, 7,7,46)
Phi=np.array([[ (p>>i)&1 for i in range(D)] for p in ann],np.uint8).reshape(len(ann),7,7,46)
def vec(v,n): return np.array([(v>>i)&1 for i in range(n)],np.uint8)
def solve_aff(M,t):
    # returns (particular, nullspace basis) or None ; over F2
    M=M.copy()%2; t=t.copy()%2; R,C=M.shape; piv=[]; r=0
    A=np.concatenate([M,t[:,None]],1)
    for c in range(C):
        p=[k for k in range(r,R) if A[k,c]]
        if not p: continue
        A[[r,p[0]]]=A[[p[0],r]]
        for k in range(R):
            if k!=r and A[k,c]: A[k]^=A[r]
        piv.append(c); r+=1
    if any(A[k,C] for k in range(r,R)): return None
    part=np.zeros(C,np.uint8)
    for i,c in enumerate(piv): part[c]=A[i,C]
    free=[c for c in range(C) if c not in piv]
    null=[]
    for f in free:
        v=np.zeros(C,np.uint8); v[f]=1
        for i,c in enumerate(piv): v[c]=A[i,f]
        null.append(v)
    return part,null
# W membership: W = span of P-side matrices
Wb=Basis()
for (y,z,c) in T[:46]:
    m=0
    for s in range(7):
        if y>>s&1: m|=z<<(7*s)
    Wb.add(m)
res={}
nW=0
for x in range(1,128):
    for y in range(1,128):
        m=0
        for s in range(7):
            if x>>s&1: m|=y<<(7*s)
        inW = Wb.reduce(m)==0
        M=np.einsum('lijk,i,j->lk',Phi,vec(x,7),vec(y,7))%2
        s=solve_aff(M,tv)
        if s is not None:
            res[(x,y)]=(inW,len(s[1]))
        nW+=inW
print("rank-one points in W:",nW)
print("(x,y) admitting a single-term fix:",len(res)," of which x⊗y in W:",sum(1 for v in res.values() if v[0]))
from collections import Counter
print("affine dims (inW):",Counter(v[1] for v in res.values() if v[0]))
print("affine dims (not inW):",Counter(v[1] for v in res.values() if not v[0]))
