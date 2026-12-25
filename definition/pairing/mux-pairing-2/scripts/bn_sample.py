# Sampled 4-point (Berg-Nikolaev) check of a pairing table with random scalings:
# <x-y,u-v> <= |x-y||u-v| for x=a A, y=b B, u=c C, v=d D.
import numpy as np, sys
exec(open('bn.py').read().split('H=Hrow(Lab)')[0])
H=Hrow(Lab); JH=np.load('JH.npy'); N=len(H)
T=np.load(sys.argv[1]) if sys.argv[1]!='MI' else H[:,None]+H[None,:]-JH
rng=np.random.default_rng(1); worst=-1
for rep in range(40):
    n=200000
    q=rng.integers(0,N,(n,4)); s=np.exp(rng.normal(0,0.7,(n,4)))
    A,B,C,D=q.T; a,b,c,d=s.T
    P=lambda i,j,si,sj: si*sj*T[i,j]
    nx=lambda i,j,si,sj: si*si*H[i]+sj*sj*H[j]-2*si*sj*T[i,j]
    lhs=P(A,C,a,c)-P(A,D,a,d)-P(B,C,b,c)+P(B,D,b,d)
    rhs=np.sqrt(np.maximum(nx(A,B,a,b),0)*np.maximum(nx(C,D,c,d),0))
    worst=max(worst,(lhs-rhs).max())
print(sys.argv[1],'max 4-point violation over 8M samples',worst)
