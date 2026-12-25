# Berg-Nikolaev 4-point inequality as an inference rule for q (8 outcomes).
# <x,v> >= <x,u> + <y,v> - <y,u> - d(x,y) d(u,v),  x=a=I(m), v=beta*I(Y), y=gam*I(Y'), u=del*I(U')
import numpy as np, math, itertools, time
from collections import Counter
def parts(n):
    res=[]
    def rec(i,cur,k):
        if i==n: res.append(tuple(cur)); return
        for b in range(k+1):
            cur.append(b); rec(i+1,cur,max(k,b+1)); cur.pop()
    rec(0,[],0); return res
PS=[p for p in parts(8) if len(set(p))>1]; N=len(PS); Lab=np.array(PS)
def Hrow(lab):  # entropies of rows of label matrix (uniform on 8 outcomes)
    s=np.sort(lab,axis=1); out=np.zeros(len(lab))
    # run lengths
    brk=np.ones_like(s,dtype=bool); brk[:,1:]=s[:,1:]!=s[:,:-1]
    for i in range(len(lab)):
        idx=np.flatnonzero(brk[i]); cnt=np.diff(np.append(idx,8))/8
        out[i]=-(cnt*np.log2(cnt)).sum()
    return out
H=Hrow(Lab)
c=lambda k:np.array([(e>>k)&1 for e in range(8)])
def canon(v):
    m={}; return tuple(m.setdefault(x,len(m)) for x in v)
idx={p:i for i,p in enumerate(PS)}
mux=canon(np.where(c(0)==0,c(1),c(2))); Y=canon(c(0)*2+c(1))
ia,ib=idx[mux],idx[Y]
def joint_H(i):
    return Hrow(Lab[i][None,:]*16+Lab)
t=time.time()
Ja=joint_H(ia); Jb=joint_H(ib)
def lo_hi(Hx,Hy,Hxy):
    I=Hx+Hy-Hxy; cxy=np.maximum(Hxy-Hy,0); cyx=np.maximum(Hxy-Hx,0)
    L=(Hx*Hy-np.sqrt(Hx*Hy*cxy*cyx))/Hxy
    return L,I
loA,hiA=lo_hi(H[ia],H,Ja); loB,hiB=lo_hi(H[ib],H,Jb)
Lg=np.load('Lglob.npy'); loA=Lg[ia].copy(); loB=Lg[ib].copy(); JHall=np.load('JH.npy')
print('q bounds direct',loA[ib],hiA[ib])
np.save('H.npy',H)
# candidate filter: y relates to a and b, u relates to a and b
best=-1;bestc=None
from scipy.optimize import minimize
cands=np.argsort(-(loB/np.sqrt(H)))[:150]   # y: big pairing with b
candu=np.argsort(-(loA/np.sqrt(H)))[:150]   # u: big pairing with a
print('filter',time.time()-t)
def bound(p,yi,ui,C):
    be,ga,de=[math.exp(min(max(z,-8),8)) for z in p]
    A=loA[ui]; B=loB[yi]; D=loA[yi]; E=loB[ui]
    dxy=1+ga*ga*H[yi]-2*ga*D; duv=de*de*H[ui]+be*be*2-2*de*be*E
    if dxy<0: dxy=0
    if duv<0: duv=0
    return (de*A+ga*be*B-ga*de*C-math.sqrt(dxy*duv))/be
for yi in cands:
    hiY=H[yi]+H[candu]-JHall[yi,candu]
    for k,ui in enumerate(candu):
        C=hiY[k]
        for st in [(0,-.7,-.7),(0,0,0),(0,-1.2,0),(0,0,-1.2),(0.5,-0.5,0.3)]:
            r=minimize(lambda p:-bound(p,yi,ui,C),st,method='Nelder-Mead',options={'xatol':1e-6,'fatol':1e-8,'maxiter':400})
            v=-r.fun
            if v>best+1e-9: best=v;bestc=(PS[yi],PS[ui],np.exp(r.x)); print(best,bestc,flush=True)
print('final',best,bestc,time.time()-t)
