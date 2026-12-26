# Build the cross-region tangent generators of D2 = P⊗P ⊎ Q⊗Q (7x7x46 family), after quotienting C-tangents (W⊗W).
import json, numpy as np, sys
from base import P,Q,vec,mat
n=46
# adapted basis of U = A⊗B (49): W = span M_i (P), complement = 3 unit vectors
MP=np.array([mat(a,b) for a,b,c in P],np.uint8)
def solve_basis(B):
    # B rows basis of F2^49; return inverse so that coords = x @ Binv
    Bm=B.copy(); I=np.eye(49,dtype=np.uint8); A=np.concatenate([Bm.T,I],1)  # columns basis: solve B^T c = x
    r=0
    for c in range(49):
        p=np.nonzero(A[r:,c])[0][0]+r; A[[r,p]]=A[[p,r]]
        rows=np.nonzero(A[:,c])[0]; rows=rows[rows!=r]; A[rows]^=A[r]; r+=1
    return A[:,49:]  # (B^T)^{-1}
# find complement
comp=[]
cur=MP.copy()
from base import rk
for u in range(49):
    e=np.zeros(49,np.uint8); e[u]=1
    if rk(np.vstack([cur,e]))>len(cur): cur=np.vstack([cur,e]); comp.append(u)
    if len(comp)==3: break
Bas=cur  # 49 rows: 46 M_i then 3 units
Binv=solve_basis(Bas)
def coords(u):  # u: 49-vector -> 49 coords (46 W, 3 K)
    return (Binv@u)%2
RD=285
def proj(cu,cv):
    """cu,cv coordinate vectors -> R vector (285)"""
    uW,uK=cu[:46],cu[46:]; vW,vK=cv[:46],cv[46:]
    out=np.zeros(RD,np.uint8)
    out[:138]=np.outer(uW,vK).reshape(138)
    out[138:276]=np.outer(uK,vW).reshape(138)
    out[276:]=np.outer(uK,vK).reshape(9)
    return out
R=[38,44,45]
cross=[(i,j) for i in range(n) for j in range(n) if i in R or j in R]
bidx={b:t for t,b in enumerate(cross)}
NB=len(cross)
def term_R_gens(a1,b1,a2,b2):
    """R-images of the A- and B-tangent generators of the term with matrices (a1⊗b1)⊗(a2⊗b2)"""
    G=[]
    for s in range(7):
        for t in range(7):
            u=mat(1<<s,b1); v=mat(1<<t,b2); G.append(proj(coords(u),coords(v)))
            u=mat(a1,1<<s); v=mat(a2,1<<t); G.append(proj(coords(u),coords(v)))
    return G
if __name__=="__main__":
    out=open('d2rows.txt','w'); nrows=0
    def emit(rv,supp):
        global nrows
        cols=[]
        for (i,j) in supp:
            if (i,j) in bidx:
                base=bidx[(i,j)]*RD
                cols.extend(base+k for k in np.nonzero(rv)[0])
        if cols:
            out.write(' '.join(map(str,sorted(cols)))+'\n'); nrows+=1
    # P terms on cross blocks
    for (i,j) in cross:
        a1,b1,_=P[i]; a2,b2,_=P[j]
        for rv in term_R_gens(a1,b1,a2,b2): emit(rv,[(i,j)])
    # Q terms: support of f_k⊗f_l, drop non-cross block (handled by P)
    fs=[[i for i in range(n) if c>>i&1] for a,b,c in Q]
    for k in range(n):
        for l in range(n):
            a1,b1,_=Q[k]; a2,b2,_=Q[l]
            supp=[(i,j) for i in fs[k] for j in fs[l]]
            for rv in term_R_gens(a1,b1,a2,b2): emit(rv,supp)
    out.close()
    # E2 rep: T⊗r + r⊗T, r = e0⊗e0⊗e45 (x=1,y=1,z=1<<45)
    x,y,z=1,1,45
    xy=coords(mat(x,y))
    E=np.zeros(NB*RD,np.uint8)
    for i in range(n):
        Mi=coords(MP[i])
        E[bidx[(i,z)]*RD:(bidx[(i,z)]+1)*RD]^=proj(Mi,xy)
        E[bidx[(z,i)]*RD:(bidx[(z,i)]+1)*RD]^=proj(xy,Mi)
    open('d2E.txt','w').write(' '.join(map(str,np.nonzero(E)[0]))+'\n')
    print("cross blocks",NB,"cols",NB*RD,"rows",nrows,"E weight",E.sum())
