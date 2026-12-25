"""Two-leg chain s <= I <= log(1+chi^2) <= log rank P, on the frame pair and carry pairs.
Carry pair at base b, n digits: Z = floor(E/b) and Z' = floor((E+t)/b) mod b^(n-1), E uniform mod b^n."""
import numpy as np
from fractions import Fraction
def stats(P):
    P=P/P.sum(); a=P.sum(1); c=P.sum(0)
    m=P>0; I=(P[m]*np.log2(P[m]/np.outer(a,c)[m])).sum()
    Q=P/np.sqrt(np.outer(a,c)); sv=np.linalg.svd(Q,compute_uv=False)
    chi=(sv**2).sum(); r=np.linalg.matrix_rank(P)
    return I,np.log2(chi),np.log2(r),np.round(sv[sv>1e-9],3)
# frame pair on three bits: Z=(a,b), Z'=(b,c)
P=np.zeros((4,4))
for a in range(2):
  for b in range(2):
    for c in range(2): P[2*a+b,2*b+c]+=1
print('frame pair  I=%.3f log(1+chi2)=%.3f log rank=%.3f'%stats(P)[:3],stats(P)[3])
def carry(b,n,t,k=1):
    N=b**n; M=b**(n-k); P=np.zeros((M,M))
    for E in range(N): P[(E//b**k)%M,((E+t)//b**k)%M]+=1
    return P
print('carry mod 8 (top two digits of E, E+1):', '%.3f %.3f %.3f'%stats(carry(2,3,1))[:3], stats(carry(2,3,1))[3])
for b in [2,3,5,7]:
  for n in [2,3,4]:
    if b**n>3000: continue
    for t in [1,b//2 or 1]:
      I,lc,lr,sv=stats(carry(b,n,t))
      print('b=%d n=%d t=%d  I=%.3f log(1+chi2)=%.3f log rank=%.3f gap(rank-chi)=%.3f'%(b,n,t,I,lc,lr,lr-lc))

# random check of the chain I <= log(1+chi^2) <= log rank on sparse random joint laws
rng=np.random.default_rng(7); worst=9
for trial in range(20000):
    n,m=rng.integers(2,7,2)
    P=rng.random((n,m))*(rng.random((n,m))<0.5)
    if (P.sum(1)==0).any() or (P.sum(0)==0).any(): continue
    I,lc,lr,_=stats(P); worst=min(worst,lc-I,lr-lc)
print('random 2-leg laws: min of (log(1+chi2)-I, log rank-log(1+chi2)) = %.2e (>= 0 expected)'%worst)
