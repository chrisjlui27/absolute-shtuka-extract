# Max-entropy coupling on the carry-free support {a+b+c=N-1} with all three marginals = Gibbs law P_N.
# Reports joint H, pairwise MI, and compares with the Z/N (with carries) uniform triple a+b=c mod N.
import numpy as np, itertools
def gibbs(N):
    from scipy.optimize import minimize_scalar
    f=lambda x: np.log(np.sum(x**np.arange(N))) - (N-1)/3*np.log(x)
    x=minimize_scalar(f,bounds=(1e-9,1-1e-12),method='bounded',options={'xatol':1e-14}).x
    w=x**np.arange(N); return w/w.sum()
def H(p): p=p[p>0]; return -np.sum(p*np.log(p))
for N in [2,3,4,5,7,11,16]:
    P=gibbs(N); S=[(a,b) for a in range(N) for b in range(N) if a+b<=N-1]
    J=np.zeros((N,N));
    for a,b in S: J[a,b]=1
    J/=J.sum()
    for it in range(20000):   # IPF on the three marginals a, b, c=N-1-a-b
        J*= (P/np.maximum(J.sum(1),1e-300))[:,None]
        J*= (P/np.maximum(J.sum(0),1e-300))[None,:]
        mc=np.zeros(N)
        for a,b in S: mc[N-1-a-b]+=J[a,b]
        for a,b in S: J[a,b]*=P[N-1-a-b]/mc[N-1-a-b]
    mc=np.zeros(N)
    for a,b in S: mc[N-1-a-b]+=J[a,b]
    err=max(abs(J.sum(1)-P).max(),abs(J.sum(0)-P).max(),abs(mc-P).max())
    HP=H(P); Hab=H(J.flatten())
    print(f"N={N:3d} H(P)={HP:.4f} logN={np.log(N):.4f} | carry-free: H(a,b)=H(abc)={Hab:.4f} I(a;b)={2*HP-Hab:.4f} TC={3*HP-Hab:.4f} | Z/N: I(a;b)=0 TC={np.log(N):.4f} | marg err {err:.1e}")
