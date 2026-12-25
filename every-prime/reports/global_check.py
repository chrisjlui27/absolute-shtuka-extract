# Every-prime route, global reading: F(N) = sum_{l^k || N} sigma_l(k) log l with sigma in [tau, U].
# Checks (1) tau = (1/2q)[v_l disc Z_l[Z/q] - wild excess], (2) bounds vs 1/2 log rad N,
# (3) comparison with OpenAI EMW jet loss log prod_{p : p does not divide v_p(n)} p.
import math
from fractions import Fraction as Fr
from sympy import factorint
def tau(l,k):
    q=l**k; return Fr((l+1)*(q-1)-(l-1)*k, 2*(l-1)*q)
def U(l,k):
    q=l**k; return tau(l,k)+Fr(1,l-1)+Fr(k+1,2*q)
# (1) discriminant reading
for l in [2,3,5,7]:
    for k in range(1,6):
        q=l**k
        d=[l**(j-1)*(j*l-j-1) for j in range(1,k+1)]          # v_l disc Q_l(zeta_{l^j})
        e=[l**(j-1)*(l-1) for j in range(1,k+1)]
        wild=sum(dj-(ej-1) for dj,ej in zip(d,e))
        iota=Fr(k*q-sum(d),2)
        assert iota==Fr(q-1,l-1)
        assert tau(l,k)==Fr(k*q-wild,2*q)==(iota+Fr(sum(ej-1 for ej in e),2))/q
print("tau = (v disc - wild)/(2q) = (iota + tame/2)/q checked for l<=7, k<=5")
# (2),(3)
worst_lo=worst_hi=0; rows=[]
X=200000
maxratio=0; minratio=9
for n in range(2,X):
    f=factorint(n)
    lr=sum(math.log(p) for p in f)
    Ft=sum(float(tau(p,k))*math.log(p) for p,k in f.items())
    FU=sum(float(U(p,k))*math.log(p) for p,k in f.items())
    emw=sum(math.log(p) for p,k in f.items() if k%p!=0)
    err=3*sum(math.log(p)/(p-1) for p in f)
    assert 0.5*lr-1e-9<=Ft<=FU<=0.5*lr+err+1e-9
    maxratio=max(maxratio,Ft/lr); minratio=min(minratio,Ft/lr)
    if n in (2**17,3**11,2*3*5*7*11*13,30030*17,2**10*3**6,9699690//19, 2**16*3): rows.append((n,round(lr,3),round(Ft,3),round(FU,3),round(emw,3)))
print(f"N<{X}: 1/2 log rad <= F_tau <= F_U <= 1/2 log rad + 3 sum log l/(l-1) holds; F_tau/log rad in [{minratio:.4f},{maxratio:.4f}]")
print("n, log rad, F_tau, F_U(upper), EMW jet loss:")
for r in rows: print(r)
