# Closed form of the Dwork/Deligne excellent lift mod l^2 on the Legendre base, and the
# arithmetic Kodaira-Spencer value Theta_l(lambda) = (phi(lambda)-lambda)/l mod l.
from math import comb
import cypari2
pari=cypari2.Pari()
def primes(n): return [int(x) for x in pari.primes([3,n])]
def hasse(l):
    m=(l-1)//2; return [comb(m,i)**2 % l for i in range(m+1)]
def C(l): 
    c=[0]*(l+1)
    for r in range(1,l): c[r]=(comb(l,r)//l*(-1)**r) % l
    return c
def mulp(a,b,p):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%p
    return r
def taylor_shift(a,s,p):  # coefficients of a(x+s), by repeated synthetic division (small ints)
    a=[x%p for x in a]; n=len(a)
    for i in range(n):
        for j in range(n-2,i-1,-1):
            a[j]=(a[j]+s*a[j+1])%p
    return a
def to_u(a,p): return taylor_shift(a,1,p)
def from_u(a,p): return taylor_shift(a,-1,p)
_Q={}
def Qpoly(l):
    if l in _Q: return _Q[l]
    H=hasse(l); CH=mulp(C(l),H,l)
    rem=to_u(CH,l)[:l]          # C*H mod (lambda-1)^l, in u
    Q=from_u([(-x)%l for x in rem],l)
    while Q and Q[-1]==0: Q.pop()
    _Q[l]=(Q,H); return Q,H
def ev(P,x,l): 
    r=0
    for c in reversed(P): r=(r*x+c)%l
    return r
def theta(lam_num,lam_den,l):
    """Theta_l for lambda = num/den in Z_l^x (den unit). None if supersingular."""
    Q,H=Qpoly(l)
    M=l*l; lam=lam_num*pow(lam_den,-1,M)%M
    h=ev(H,lam%l,l)
    if h==0: return None
    g=(lam%l)*ev(Q,lam%l,l)*pow(h,-1,l)%l    # lambda^l Q/H mod l
    delta=((lam-pow(lam,l,M))//l)%l if (lam-pow(lam,l,M))%l==0 else None
    d=((lam-pow(lam,l,M))%M)//l
    return (g-d)%l   # (phi-lambda)/l = (lambda^l - lambda)/l + g = -delta + g
if __name__=="__main__":
    bad=[l for l in primes(400) if len(Qpoly(l)[0])-1>(l-1)//2]
    print("primes <400 where remainder degree exceeds (l-1)/2 (closed form would fail):",bad)
    # CM check: lambda=-1 (j=1728, CM by Z[i]) is a canonical lift at ordinary l (l = 1 mod 4)
    out=[(l,theta(-1,1,l)) for l in primes(400) if l%4==1]
    print("Theta_l(-1), l=1 mod 4 (<400): nonzero at",[l for l,t in out if t!=0], "of",len(out))
    out2=[(l,theta(2,1,l)) for l in primes(400) if l%4==1]
    print("Theta_l(2): nonzero at",[l for l,t in out2 if t!=0])
    # non-CM control lambda=3, 5: expect ~1/l zeros
    for lam in (3,5,-2):
        z=[l for l in primes(400) if l>lam+2 and theta(lam,1,l)==0]
        print(f"non-CM control lambda={lam}: zeros of Theta at l<400:",z)
