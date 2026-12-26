import numpy as np
from scipy.optimize import minimize
exec(open('tri2.py').read().split('best=9')[0])
rng=np.random.default_rng(11)
res=[]
for t in range(400):
    k=tuple(rng.integers(2,4,size=3))
    r=minimize(viol,rng.normal(size=int(np.prod(k)))*3,args=(k,),method='Nelder-Mead',options={'maxiter':8000})
    res.append((r.fun,k,r.x))
res.sort(key=lambda z:z[0])
for f,k,x in res[:3]:
    for _ in range(5):
        r=minimize(viol,x,args=(k,),method='Nelder-Mead',options={'maxiter':20000,'xatol':1e-12,'fatol':1e-16}); x=r.x
    P=np.exp(np.clip(x,-40,40)); P/=P.sum(); P=P.reshape(k)
    hs=[H(P.sum((1,2))),H(P.sum((0,2))),H(P.sum((0,1))),H(P.sum(2)),H(P.sum(0)),H(P.sum(1)),H(P)]
    print(k,'viol deg',np.degrees(-r.fun)); print(' hA hB hC hAB hBC hAC hABC',np.round(hs,6))
