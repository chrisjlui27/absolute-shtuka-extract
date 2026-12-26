# Certificate map Lambda_c = (pi_W ⊗ id_C) ⊗ theta_c : V2 -> W⊗C1 (three pieces, one per R column).
import numpy as np, json
from d2gen import *
from lam import term_entries, bits
from collections import defaultdict
from base import rk
C=json.load(open('cert.json')); hj=C['hj']
Rc=[38,44,45]
UC=[coords(np.eye(49,dtype=np.uint8)[u]) for u in range(49)]
def lamc(entries):
    out=np.zeros((3,n,n),np.uint8)
    for (s,s2,t,t2,i,j) in entries:
        if j not in Rc: continue
        u2=s2*7+t2
        if hj[j]>>u2&1: out[Rc.index(j),:,i]^=UC[s*7+t][:46]
    return out
terms=[(P[i],P[j]) for i in range(n) for j in range(n)]+[(Q[i],Q[j]) for i in range(n) for j in range(n)]
cnt=defaultdict(int)
for x,y in terms:
    for e in term_entries(*x,*y): cnt[e]+=1
E=[e for e,v in cnt.items() if (v//2)%2]
L=lamc(E); S=L.sum(0)%2
print("Lambda_c(E2): sum == identity:",(S==np.eye(n,dtype=np.uint8)).all(),"rank",rk(S),"piece ranks",[rk(L[m]) for m in range(3)])
bad=0;ng=0
for x,y in terms:
    a1,b1,c1=x;a2,b2,c2=y
    gens=[term_entries(1<<s,b1,c1,1<<s2,b2,c2) for s in range(7) for s2 in range(7)]
    gens+=[term_entries(a1,1<<s,c1,a2,1<<s2,c2) for s in range(7) for s2 in range(7)]
    gens+=[term_entries(a1,b1,1<<i,a2,b2,1<<j) for i in range(n) for j in Rc]  # other C-tangent gens touch no R column
    for g in gens:
        ng+=1
        if (lamc(g).sum(0)%2).any(): bad+=1
print("tangent generators checked",ng,"not killed",bad)
