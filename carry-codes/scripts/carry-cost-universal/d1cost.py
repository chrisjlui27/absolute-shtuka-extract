import json, numpy as np
from search1 import mat
from run_cost import analyze
J=json.load(open("PQ77.json")); P=[tuple(u) for u in J["P"]]; Q=[tuple(u) for u in J["Q"]]
n=len(P)
# express q_j in p basis over F2: solve via elimination on 49-bit matrices
piv={}
for i,(y,z) in enumerate(P):
    v,mk=mat(y,z,7),1<<i
    while v:
        h=v.bit_length()-1
        if h in piv: v^=piv[h][0]; mk^=piv[h][1]
        else: break
    piv[v.bit_length()-1]=(v,mk)
def express(m):
    v,mk=m,0
    while v:
        h=v.bit_length()-1; v^=piv[h][0]; mk^=piv[h][1]
    return mk
# careful: mk tracks combination of original P vectors
mu=np.array([[ (express(mat(y,z,7))>>i)&1 for i in range(n)] for (y,z) in Q],dtype=np.uint8)
# invert mu over F2
A=np.concatenate([mu,np.eye(n,dtype=np.uint8)],1)
r=0
for c in range(n):
    p=next(k for k in range(r,n) if A[k,c]); A[[r,p]]=A[[p,r]]
    for k in range(n):
        if k!=r and A[k,c]: A[k]^=A[r]
    r+=1
inv=A[:,n:]
assert ((mu.astype(int)@inv.astype(int))%2==np.eye(n)).all()
# dependency terms: (y,z, c) with factors ordered (C-factor? keep (7,7,46)): term (y, z, e_i) and (y,z,f_j)
terms=[(y,z,1<<i) for i,(y,z) in enumerate(P)]
for j,(y,z) in enumerate(Q):
    f=sum(int(inv[i,j])<<i for i in range(n))
    terms.append((y,z,f))
analyze(terms,(7,7,n),"minimal-rank T 7x7x46, P⊎Q",search=True,maxsol=1)
from gf2 import Basis
from run_cost import carry, tangent_gens, rank1
d=(7,7,n); B=Basis()
for g in tangent_gens(terms,d): B.add(g)
E=carry(terms,d)
print("verify E+r in Tan:", B.reduce(E^rank1(1,1,1<<45,d))==0, " E in Tan:",B.reduce(E)==0)
json.dump({"terms":terms},open("D1terms.json","w"))
