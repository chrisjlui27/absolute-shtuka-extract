import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(3)
def H(p): p=p.ravel(); p=p[p>1e-300]; return -(p*np.log2(p)).sum()
def U(hA,hB,hAB): return np.arccos(np.sqrt(np.clip(hA/hAB,0,1)))+np.arccos(np.sqrt(np.clip(hB/hAB,0,1)))
def viol(x,k):
    P=np.exp(np.clip(x,-40,40)); P/=P.sum(); P=P.reshape(k)
    hA=H(P.sum((1,2)));hB=H(P.sum((0,2)));hC=H(P.sum((0,1)))
    if min(hA,hB,hC)<1e-3: return 1.0
    return -(U(hA,hC,H(P.sum(1)))-U(hA,hB,H(P.sum(2)))-U(hB,hC,H(P.sum(0))))
best=9
for t in range(300):
    k=tuple(rng.integers(2,5,size=3))
    r=minimize(viol,rng.normal(size=int(np.prod(k)))*3,args=(k,),method='Nelder-Mead',options={'maxiter':6000})
    if r.fun<best: best=r.fun; print(t,k,np.degrees(-r.fun),flush=True)
