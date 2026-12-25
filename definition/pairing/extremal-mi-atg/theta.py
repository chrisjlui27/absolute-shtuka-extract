# Spectral value of the addition tensor of Z/N at its own prime vs elsewhere.
# theta_N = min_{0<x<1} (sum_{i<N} x^i) / x^{(N-1)/3}  (Tao slice rank / KSS-Norin-Pebody constant)
# = exp of max entropy of a law on {0..N-1} with mean (N-1)/3 (Gibbs).  Natural logs.
import numpy as np
from scipy.optimize import minimize_scalar, brentq
def theta(N):
    f=lambda x: np.log(np.sum(x**np.arange(N))) - (N-1)/3*np.log(x)
    r=minimize_scalar(f,bounds=(1e-9,1-1e-12),method='bounded',options={'xatol':1e-14})
    return np.exp(r.fun), r.x
def maxent(N):
    t,x=theta(N); w=x**np.arange(N); P=w/w.sum()
    return -np.sum(P*np.log(P)), P
print("N   theta_N   theta_N/N   maxent-check   D=logN-log theta (nats)")
for N in [2,3,4,5,7,8,9,11,13,16,25,27,32,64,81,125,243,1024,4096]:
    t,_=theta(N); H,P=maxent(N)
    print(f"{N:5d} {t:10.5f} {t/N:9.5f} {abs(np.log(t)-H):.1e} {np.log(N)-np.log(t):.5f}")
# continuum limit: max diff entropy on [0,1] with mean 1/3: density b e^{-bx}/(1-e^{-b})
g=lambda b: 1/b-1/np.expm1(b)-1/3
b=brentq(g,0.1,50); h=np.log((1-np.exp(-b))/b)+b/3
print("continuum beta=%.6f  c=exp(h)=%.6f  D_inf=-h=%.6f nats"%(b,np.exp(h),-h))
# cyclic (Witt, carries) Z/p^n vs elementary (Z/p)^n at place p, both order p^n
print("\np n  log|G|   cyclic value  elementary value  (nats; cyclic=log theta_{p^n}, elem=n log theta_p)")
for p in [2,3,5]:
    for n in [1,2,3,4,6]:
        N=p**n; print(p,n,f"{np.log(N):8.4f} {np.log(theta(N)[0]):10.4f} {n*np.log(theta(p)[0]):10.4f}")
