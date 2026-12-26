# Theta_l(E)=0 (canonical mod l^2) <=> rho-bar_{E,l}|G_l tamely ramified (split over Q_l^ur, Serre-Tate q = 1 mod l^2)
# <=> (Gross, Coleman-Voloch) a companion form g of weight l-1, level N, with a_p(g) = a_p(f)/p mod l.
# Test: common generalized eigenspace mod l of T_p - a_p(f)*p^{-1} on cuspidal modular symbols of weight l-1, level N.
import sys
import cypari2; pari=cypari2.Pari(); pari.allocatemem(4*10**9)
from theta import theta
def companion(a,b,c,l,P=50):
    E=pari(f"ellinit(ellminimalmodel(ellinit([0,{b-a},0,{-a*b},0])))")
    N=int(pari.ellglobalred(E)[0])
    M=pari(f"msinit({N},{l-1},1)"); S=pari.mscuspidal(M)[0]
    ps=[int(p) for p in pari.primes([2,P]) if N%int(p) and int(p)!=l]
    d=None; K=None
    for p in ps:
        Tp=pari.mshecke(M,p,S)
        if int(pari.denominator(Tp))%l==0: return None
        if d is None: d=int(pari.matsize(Tp)[0]); K=pari.Mod(pari.matid(d),l)
        k0=int(pari.matsize(K)[1])
        if k0==0: break
        target=int(pari.ellak(E,p))*pow(p,-1,l)%l
        Np=pari.Mod(Tp-target*pari.matid(d),l)*K
        X=pari("(K,B)->matinverseimage(K,B)")(K,Np)
        K=K*pari.matker(X**k0)
    k=int(pari.matsize(K)[1])
    return N,k
cases=[(1,48,49),(1,512,513),(7,9,16),(1,26,27),(1,8,9),(1,63,64),(3,13,16),(17,64,81),(1,242,243),(1,224,225)]
l=int(sys.argv[1]) if len(sys.argv)>1 else 5
for (a,b,c) in cases:
    if (a*b*c)%l==0: continue
    E=pari(f"ellinit([0,{b-a},0,{-a*b},0])")
    ap=int(pari.ellap(E,l))
    if ap%l==0: print(a,b,c,"supersingular at",l); continue
    t=theta(-b,a,l)
    r=companion(a,b,c,l)
    print(f"{a}+{b}={c}: Theta_{l}={t} (canonical mod l^2: {t==0}) | companion eigensystem in weight {l-1}: N,dim = {r}",flush=True)
