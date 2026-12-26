import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(0)
E=[(a,b,c) for a in (0,1) for b in (0,1) for c in (0,1)]
m=np.array([b if a==0 else c for a,b,c in E]); Y=np.array([2*a+b for a,b,c in E])
c0=np.array([a for a,b,c in E]); c1=np.array([b for a,b,c in E])
def H(p): p=p.ravel(); p=p[p>1e-300]; return -(p*np.log2(p)).sum()
def fl(ha,hb,hab):
    th=np.arccos(np.sqrt(np.clip(ha/hab,0,1)))+np.arccos(np.sqrt(np.clip(hb/hab,0,1)))
    return np.sqrt(ha*hb)*np.cos(th)
def joint(P,f,k): return np.array([P[f==v].sum(0) for v in range(k)])
def obj(x,k):
    W=np.exp(np.clip(x.reshape(8,k),-30,30)); W/=W.sum(1,keepdims=True); P=W/8
    hx=3+H(P.sum(0))-H(P)   # H(X) for asymptotic function = I(X;E)
    # conditional entropies H(V|X) for V function of E, asymptotic: H(V,X)=hx+H(V|X)
    def hj(f,k2,hv): return hx + (H(joint(P,f,k2)) - H(P.sum(0)))  # hx + H(V|U)
    hmx=hj(m,2,1); hyx=hj(Y,4,2); h0x=hj(c0,2,1); h1x=hj(c1,2,1)
    pmx=fl(1,hx,hmx); pyx=max(fl(2,hx,hyx), fl(1,hx,h0x)+fl(1,hx,h1x))
    am=np.arccos(np.clip(pmx/np.sqrt(hx),-1,1)); ay=np.arccos(np.clip(pyx/np.sqrt(2*hx),-1,1))
    return am+ay
best=9
for k in (2,3,4):
  for t in range(80):
    r=minimize(obj,rng.normal(size=8*k)*3,args=(k,),method='Nelder-Mead',options={'maxiter':6000})
    if r.fun<best: best=r.fun; print(k,np.degrees(best),'q>=',np.sqrt(2)*np.cos(best),flush=True)
