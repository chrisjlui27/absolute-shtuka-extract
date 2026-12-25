"""R1 (ATG tensor value of the addition tensor of Z/N at p) vs R2 (three-point frobeniusLimit /
Han syzygy gap of x^N, y^N, (x+y)^N over F_p, and its Hilbert-Kunz colength).
R2 engine: delta_syz / han_star from ../hk-frobenius-limit/hk.py (615/615 agreement with Alpoge HN engine)."""
import sys; sys.path.insert(0,'../hk-frobenius-limit'); sys.path.insert(0,'../track37-frobenius-limit')
from hk import delta_syz, delta_han_int, delta_alpoge
import numpy as np
from scipy.optimize import minimize_scalar
def logtheta(N):
    if N==1: return 0.0
    m=(N-1)/3; f=lambda b: np.log(np.sum(np.exp(-b*np.arange(N))))+m*b
    return minimize_scalar(f,bounds=(1e-9,60),method='bounded',options={'xatol':1e-13}).fun
D=lambda N: np.log(N)-logtheta(N)
def ppart(N,p):
    q=1
    while N%p==0: N//=p; q*=p
    return q,N
print("N  p | q=p^v  m | R1: value log m+log th_q, loss D_q | R2: gap_p gap_0  gap_p/N  q*gap_p(m)  colength_p/N^2 colength_0/N^2")
rows=[]
for p in [2,3,5,7]:
    for N in range(1,28):
        q,m=ppart(N,p)
        gp=delta_syz(N,N,N,p); g0=delta_syz(N,N,N,10007)
        assert gp==delta_han_int(N,N,N,p)
        if N<=9: assert gp==delta_alpoge(N,N,N,p)
        gm=delta_syz(m,m,m,p); assert gp==q*gm, (N,p)
        S=3*N; ell=lambda g:(S*S+g*g-6*N*N)/4
        r1v=np.log(m)+logtheta(q); r1l=D(q) if q>1 else 0.0
        rows.append((p,N,q,m,r1l,gp,g0))
        print(f"{N:2d} {p} | {q:3d} {m:3d} | {r1v:7.4f}  {r1l:.4f} | {gp:3d} {g0:2d}  {gp/N:.4f}  {q*gm:3d}  {ell(gp)/N**2:.4f} {ell(g0)/N**2:.4f}")
    print()
# Frobenius invariance check and strict growth of D on p-powers
print("p-powers: normalized R2 gap and colength constant in k, R1 loss strictly increasing")
for p in [2,3,5]:
    for k in range(0,4 if p<5 else 3):
        q=p**k; g=delta_han_int(q,q,q,p)
        print(f" p={p} k={k} q={q}: gap/q={float(g/q):.4f} colength/q^2={(9*q*q+g*g-6*q*q)/4/q/q:.4f}  D_q={D(q) if q>1 else 0:.5f}")
# delta_p(m,m,m) for p not dividing m
print("\ndelta_p(m,m,m)/m for p∤m (R2 loss of the prime-to-p part):")
for p in [2,3,5,7]:
    print(' p=%d:'%p, [(m,int(delta_han_int(m,m,m,p))) for m in range(1,40) if m%p and delta_han_int(m,m,m,p)>m%2][:12],
          ' (listed only when larger than the char-0 value m mod 2)')
