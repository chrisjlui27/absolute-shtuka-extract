import numpy as np, itertools, random, sys
from d2gen import *
from base import rk
# pi2 T spaces for P (i,j) and Q (k,l) terms: store as basis arrays
def span_basis(G):
    M=np.array(G,np.uint8)%2; r=0; R_,C=M.shape
    for c in range(C):
        p=np.nonzero(M[r:,c])[0]
        if p.size==0: continue
        p=p[0]+r; M[[r,p]]=M[[p,r]]
        rows=np.nonzero(M[:,c])[0]; rows=rows[rows!=r]; M[rows]^=M[r]; r+=1
        if r==R_: break
    return M[:r]
import pickle, os
if os.path.exists('pi2.pkl'):
    TP,TQ=pickle.load(open('pi2.pkl','rb'))
else:
    TP={};TQ={}
    for i in range(n):
        for j in range(n):
            TP[i,j]=span_basis(term_R_gens(P[i][0],P[i][1],P[j][0],P[j][1]))
            TQ[i,j]=span_basis(term_R_gens(Q[i][0],Q[i][1],Q[j][0],Q[j][1]))
    pickle.dump((TP,TQ),open('pi2.pkl','wb'))
fvec=np.array([vec(c,n) for a,b,c in Q],np.uint8)   # f_k as rows
xy=coords(mat(1,1))
Ebar=np.zeros((n,n,RD),np.uint8)
for i in range(n):
    Ebar[i,45]^=proj(coords(MP[i]),xy); Ebar[45,i]^=proj(xy,coords(MP[i]))
def bound(psiP,psiQ,psiE):
    """psiP[i,j] in F2^s: image of e_i e_j ; psiQ[k,l]: image of f_k f_l; returns rank of phi(E)psi^T, dim Y"""
    Ys=[TP[i,j] for i in range(n) for j in range(n) if psiP[i,j].any()]+[TQ[k,l] for k in range(n) for l in range(n) if psiQ[k,l].any()]
    Y=span_basis(np.vstack(Ys)) if Ys else np.zeros((0,RD),np.uint8)
    # E image: sum_{ij} Ebar[i,j] ⊗ psiE[i,j]  -> matrix RD x s
    M=np.einsum('ijr,ijs->rs',Ebar.astype(np.int64),psiE.astype(np.int64))%2
    # rank of M modulo Y (row space quotient): rank([Y; M^T]) - rank(Y) on columns... M columns are R-vectors
    cols=M.T  # s x RD
    return rk(np.vstack([Y,cols]))-len(Y), len(Y)
