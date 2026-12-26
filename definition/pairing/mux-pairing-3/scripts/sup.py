import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(7)
def H(p): p=p.ravel(); p=p[p>1e-300]; return -(p*np.log2(p)).sum()
def fl(ha,hb,hab):
    ca=np.sqrt(ha/hab); cb=np.sqrt(hb/hab)
    th=np.arccos(np.clip(ca,0,1))+np.arccos(np.clip(cb,0,1))
    return np.sqrt(ha*hb)*np.cos(th)
def viol(x,k):
    ka,k1,k2=k
    p1=np.exp(np.clip(x[:k1],-30,30));p1/=p1.sum(); p2=np.exp(np.clip(x[k1:k1+k2],-30,30));p2/=p2.sum()
    W=np.exp(np.clip(x[k1+k2:],-30,30)).reshape(k1,k2,ka); W/=W.sum(2,keepdims=True)
    P=p1[:,None,None]*p2[None,:,None]*W   # b1,b2,a
    ha=H(P.sum((0,1))); h1=H(p1); h2=H(p2)
    if min(ha,h1,h2)<1e-3: return 1
    v=fl(ha,h1+h2,H(P)) - fl(ha,h1,H(P.sum(1))) - fl(ha,h2,H(P.sum(0)))
    return v  # want >=0; minimise
best=9
for t in range(300):
    k=tuple(rng.integers(2,4,size=3))
    n=k[1]+k[2]+k[0]*k[1]*k[2]
    r=minimize(viol,rng.normal(size=n)*3,args=(k,),method='Nelder-Mead',options={'maxiter':6000})
    if r.fun<best: best=r.fun; print(t,k,r.fun,flush=True)
