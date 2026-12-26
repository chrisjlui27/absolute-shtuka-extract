import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(0)
E=[(a,b,c) for a in (0,1) for b in (0,1) for c in (0,1)]
m=np.array([b if a==0 else c for a,b,c in E]); Y=np.array([2*a+b for a,b,c in E])
def H(p): p=p[p>1e-15]; return -(p*np.log2(p)).sum()
def stats(W):  # W: 8 x k channel rows
    P=W/8.0
    pu=P.sum(0); HU=H(pu); IUE=3+HU-H(P.ravel())  # I(U;E)=H(E)+H(U)-H(E,U)
    Pm=np.array([P[m==v].sum(0) for v in (0,1)]); IUm=1+HU-H(Pm.ravel())
    PY=np.array([P[Y==v].sum(0) for v in range(4)]); IUY=2+HU-H(PY.ravel())
    return IUE,IUm,IUY
def ang(r): return np.arccos(np.sqrt(np.clip(r,0,1)))
def obj(x,k):
    W=np.exp(x.reshape(8,k)); W/=W.sum(1,keepdims=True)
    d,a,b=stats(W)
    hm=d+1-a; hy=d+2-b
    return ang(1/hm)+ang(d/hm)+ang(d/hy)+ang(2/hy)
best=9
for k in (2,3,4,6,8):
  for t in range(40):
    x0=rng.normal(size=8*k)*2
    r=minimize(obj,x0,args=(k,),method='Nelder-Mead' if k<3 else 'L-BFGS-B',options={'maxiter':4000})
    if r.fun<best: best=r.fun; print(k,np.degrees(best),flush=True)
print('union path',np.degrees(ang(1/2.5)+ang(2/2.5)),'flat',np.degrees(np.arccos(0.5/np.sqrt(2))))
