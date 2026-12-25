"""Checks for the R1-vs-R2 memo.
(1) Frobenius-graph syzygy bound: gap_p(N,N,N) >= 3N - 2q for every p-power q >= N (hand proof in memo).
(2) Discrepancy families: (a) p odd, N = 2q: R2 gap = 0 = char-0 gap, R1 loss D_q > 0;
    (b) p does not divide N, N close below a p-power: R2 gap > char-0 gap, R1 loss = 0.
(3) R1 as a tensor-power degree count: (1/n) log #{a in [0,q)^n : |a| <= n(q-1)/3} -> log theta_q.
(4) D_N strictly increasing in N (hand proof via g' > 0 on (0, log 2]); g'(log 2) value."""
import sys; sys.path.insert(0,'../hk-frobenius-limit'); sys.path.insert(0,'../track37-frobenius-limit')
from hk import delta_han_int, delta_syz
import numpy as np
from math import log, lgamma
from scipy.optimize import minimize_scalar
def logtheta(N):
    m=(N-1)/3; f=lambda b: np.log(np.sum(np.exp(-b*np.arange(N))))+m*b
    return minimize_scalar(f,bounds=(1e-9,60),method='bounded',options={'xatol':1e-13}).fun
print("(1) gap_p(N,N,N) >= 3N-2q, q = least p-power >= N")
bad=0; tight=0; tot=0
for p in [2,3,5,7,11]:
    for N in range(1,80):
        q=1
        while q<N: q*=p
        g=int(delta_han_int(N,N,N,p)); tot+=1
        if g<3*N-2*q: bad+=1; print('  FAIL',p,N,g,3*N-2*q)
        if g==3*N-2*q: tight+=1
print(f"  {tot} cases, {bad} failures, bound attained in {tight}")
print("(2a) p odd, N=2q: R2 gap_p, gap_0, R1 loss D_q")
for p in [3,5,7]:
    for k in [1,2]:
        q=p**k; N=2*q
        print(f"  p={p} N={N}: gap_p={delta_syz(N,N,N,p) if N<=30 else int(delta_han_int(N,N,N,p))} gap_0={delta_syz(N,N,N,10007) if N<=30 else 0}  D_q={log(q)-logtheta(q):.4f}")
print("(2b) p∤N: R2 gap_p vs gap_0 (R1 loss = 0 since X^N-1 separable)")
for p,N in [(2,7),(2,15),(2,31),(3,8),(3,26),(5,4),(5,24),(7,6),(7,48)]:
    g=int(delta_han_int(N,N,N,p)); g0=N%2
    print(f"  p={p} N={N}: gap_p={g} gap_0={g0} (3N-2q={3*N-2*p**int(np.ceil(np.log(N)/np.log(p)-1e-12))})")
print("(3) tensor-power count: (1/n) log #{a in [0,q)^n : |a| <= n(q-1)/3}  vs  log theta_q")
for q in [2,3,4,5,8]:
    out=[]
    for n in [30,300,3000]:
        # log-domain convolution count of sum <= floor(n(q-1)/3)
        c=np.array([0.0]); 
        dist=np.zeros(1); dist[0]=1.0; logscale=0.0
        for _ in range(n):
            dist=np.convolve(dist,np.ones(q)); s=dist.max(); dist/=s; logscale+=log(s)
        T=int(np.floor(n*(q-1)/3)); cnt=log(dist[:T+1].sum())+logscale
        out.append(cnt/n)
    print(f"  q={q}: n=30,300,3000 -> {out[0]:.4f} {out[1]:.4f} {out[2]:.4f};  log theta_q = {logtheta(q):.4f}")
print("(4) g'(u) = 1/u - 1/(e^u-1) - 1/3 at u = log 2:", 1/log(2)-1/(2-1)-1/3)
Ds=[log(N)-logtheta(N) for N in range(2,400)]
print("    D_N strictly increasing for 2<=N<400:", all(b>a for a,b in zip(Ds,Ds[1:])))
