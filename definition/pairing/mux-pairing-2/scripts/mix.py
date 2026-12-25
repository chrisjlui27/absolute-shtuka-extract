# Mixed tables T = (1-lam) Floor + lam MI: smallest lam passing triangle, superadditivity, sampled 4-point.
import numpy as np, sys
exec(open('bn.py').read().split('H=Hrow(Lab)')[0])
H=Hrow(Lab); JH=np.load('JH.npy'); N=len(H); I=H[:,None]+H[None,:]-JH; F=np.load('Lglob.npy')
sq=np.sqrt(H[:,None]*H[None,:])
c=lambda k:np.array([(e>>k)&1 for e in range(8)])
def canon(v):
    m={}; return tuple(m.setdefault(x,len(m)) for x in v)
idx={p:i for i,p in enumerate(PS)}
a=idx[canon(np.where(c(0)==0,c(1),c(2)))]; b=idx[canon(c(0)*2+c(1))]
for lam in [float(x) for x in sys.argv[1:]]:
    T=(1-lam)*F+lam*I
    D=np.arccos(np.clip(T/sq,-1,1)); tri=0
    for k in range(N): tri=max(tri,(D-(D[:,k:k+1]+D[k:k+1,:])).max())
    rng=np.random.default_rng(2); worst=-1
    for rep in range(20):
        n=200000; q=rng.integers(0,N,(n,4)); s=np.exp(rng.normal(0,0.7,(n,4)))
        A,B,C,Dd=q.T; a_,b_,c_,d_=s.T
        P=lambda i,j,si,sj: si*sj*T[i,j]
        nx=lambda i,j,si,sj: si*si*H[i]+sj*sj*H[j]-2*si*sj*T[i,j]
        lhs=P(A,C,a_,c_)-P(A,Dd,a_,d_)-P(B,C,b_,c_)+P(B,Dd,b_,d_)
        rhs=np.sqrt(np.maximum(nx(A,B,a_,b_),0)*np.maximum(nx(C,Dd,c_,d_),0))
        worst=max(worst,(lhs-rhs).max())
    print('lam',lam,'q',T[a,b],'triangle viol',tri,'4-point worst',worst,flush=True)
