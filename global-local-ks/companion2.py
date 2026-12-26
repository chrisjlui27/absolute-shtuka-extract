# Companion-form test via q-expansions: does some g in S_{l-1}(Gamma0(N), Z) satisfy
#   a_n(g) = n^{l-2} a_n(f) mod l  for all n <= B with l not dividing n ?   (g = theta^{l-2} f away from l)
# By Gross / Coleman-Voloch this holds iff rho-bar_{E,l} is tamely ramified (locally split) at l,
# which by Serre-Tate should be iff Theta_l(E) = 0 (E canonical mod l^2).
import sys, cypari2
pari=cypari2.Pari(); pari.allocatemem(6*10**9)
from theta import theta
def test(a,b,c,l):
    E=pari(f"ellinit(ellminimalmodel(ellinit([0,{b-a},0,{-a*b},0])))")
    N=int(pari.ellglobalred(E)[0]); k=l-1
    psi=int(pari(f"{N}*prod(i=1,#factor({N})[,1],1+1/factor({N})[i,1])"))
    B=k*psi//12+5
    mf=pari(f"mfinit([{N},{k}],1)")
    C=pari(f"(mf)->matconcat(apply(F->Col(mfcoefs(F,{B})[2..{B}+1]), mfbasis(mf)))")(mf)   # columns = forms, rows n=1..B
    Z=pari.matrixqz(C,l) if int(pari.denominator(C))==1 else pari.matrixqz(C,-2)   # l-saturate the integral basis
    an=pari.ellan(E,B)
    h=[ (pow(n,l-2,l)*int(an[n-1]))%l for n in range(1,B+1)]
    rows=[n-1 for n in range(1,B+1) if n%l]
    Zr=pari(f"(Z,r)->Mod(matrix(#r,#Z,i,j,Z[r[i]+1,j]),{l})")(Z,rows)
    hr=pari(f"(h,r)->Mod(vectorv(#r,i,h[r[i]+1]),{l})")(h,rows)
    r0=int(pari.matrank(Zr)); r1=int(pari.matrank(pari.matconcat([Zr,hr])))
    return N,B,int(pari.matsize(Z)[1]),r0==r1
l=int(sys.argv[1])
cases=[(1,48,49),(1,512,513),(7,9,16),(1,26,27),(1,8,9),(1,63,64),(3,13,16),(17,64,81),(1,242,243)]
for (a,b,c) in cases:
    if (a*b*c)%l==0: continue
    ap=int(pari.ellap(pari(f"ellinit([0,{b-a},0,{-a*b},0])"),l))
    if ap%l==0: print(a,b,c,"supersingular"); continue
    t=theta(-b,a,l)
    print(f"{a}+{b}={c}: Theta_{l}={t} canonical={t==0} | N,B,dim,companion exists = {test(a,b,c,l)}",flush=True)
