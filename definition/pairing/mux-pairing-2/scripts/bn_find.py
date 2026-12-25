import numpy as np, sys
exec(open('bn.py').read().split('H=Hrow(Lab)')[0])
H=Hrow(Lab); JH=np.load('JH.npy'); N=len(H)
T=np.load('Lglob.npy'); I=H[:,None]+H[None,:]-JH
exact=np.abs(T-I)<1e-9
rng=np.random.default_rng(1); found=[]
for rep in range(40):
    n=200000
    q=rng.integers(0,N,(n,4)); s=np.exp(rng.normal(0,0.7,(n,4)))
    A,B,C,D=q.T; a,b,c,d=s.T
    P=lambda i,j,si,sj: si*sj*T[i,j]
    nx=lambda i,j,si,sj: si*si*H[i]+sj*sj*H[j]-2*si*sj*T[i,j]
    lhs=P(A,C,a,c)-P(A,D,a,d)-P(B,C,b,c)+P(B,D,b,d)
    rhs=np.sqrt(np.maximum(nx(A,B,a,b),0)*np.maximum(nx(C,D,c,d),0))
    v=lhs-rhs
    for k in np.flatnonzero(v>1e-6):
        found.append((v[k],A[k],B[k],C[k],D[k],exact[A[k],D[k]],exact[B[k],C[k]]))
found.sort(reverse=True)
print(len(found))
one=[f for f in found if f[5]!=f[6]]
print('with exactly one of the two minus-pairs exact (forces the other up):',len(one))
for f in found[:8]:
    v,A,B,C,D,e1,e2=f
    print(round(v,4),PS[A],PS[B],PS[C],PS[D],'xv exact',e1,'yu exact',e2, 'floors',T[A,D],I[A,D],T[B,C],I[B,C])
