"""Checks for the three-leg clause bounds.
D_N = log N - log theta_N, theta_N = min_{0<x<1} (1+...+x^(N-1)) / x^((N-1)/3).
Hand proof (memo sec 4): D_N = max_beta phi_N(beta), phi_N = phi_inf - g(beta/N),
phi_inf(beta) = -beta/3 - log((1-e^-beta)/beta), g(u) = log(u/(1-e^-u)) - u/3."""
import numpy as np
from scipy.optimize import minimize_scalar, brentq
def logtheta(N):
    m=(N-1)/3
    f=lambda b: np.log(np.sum(np.exp(-b*np.arange(N))))+m*b   # x=e^-b
    r=minimize_scalar(f,bounds=(1e-9,60),method='bounded',options={'xatol':1e-13})
    return r.fun, r.x
def D(N): return np.log(N)-logtheta(N)[0]
phi_inf=lambda b: -b/3-np.log((1-np.exp(-b))/b)
r=minimize_scalar(lambda b:-phi_inf(b),bounds=(1e-6,20),method='bounded',options={'xatol':1e-13})
Dinf,bstar=-r.fun,r.x
print('D_inf = %.6f at beta* = %.5f'%(Dinf,bstar))
print('D_2 = %.6f ; exact log(2^(5/3)/3) = %.6f'%(D(2),np.log(2**(5/3)/3)))
g=lambda u: np.log(u/(1-np.exp(-u)))-u/3
us=np.linspace(1e-6,np.log(2),100001); print('min g on (0,log2] = %.3e (>=0 needed)'%g(us).min())
print('g root u* = %.4f'%brentq(g,1,10))
print(' N   D_N      beta_N/N  D_inf-bstar/(6N)  D_2<=D_N<D_inf')
prev=0; mono=True
for N in list(range(2,40))+[64,81,125,243,343,729,1000,2187,4096]:
    d=D(N); u=logtheta(N)[1]
    ok=(D(2)-1e-12<=d<Dinf) and (u<=np.log(2)+1e-9) and d>=Dinf-bstar/(6*N)-1e-12
    if N<40: mono&= d>prev-1e-12; prev=d
    if N in (2,3,4,5,7,8,9,11,16,25,27,32,64,81,125,243,729,4096): print('%4d %.5f  %.5f   %.5f        %s'%(N,d,u,Dinf-bstar/(6*N),ok))
    assert ok,N
print('D_N increasing for N<40:',mono)
print('\nonce vs n times:  D_{p^n} (cyclic, carries)  vs  n*D_p (elementary, no carries)')
for p in [2,3,5,7]:
    for n in [1,2,3,4,6]:
        if p**n>5000: continue
        print('p=%d n=%d  cyclic %.4f   elementary %.4f'%(p,n,D(p**n),n*D(p)))
        if n>=2: assert D(p**n)<n*D(p)
