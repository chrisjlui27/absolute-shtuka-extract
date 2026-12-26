# Kato d=2 height of the triple's 1-motive M_T = [Z -> G_m^3/G_m, 1 -> (a:b:c)], a+b=c coprime.
# Local datum: tau_v = (log|a|_v, log|b|_v, log|c|_v) mod diagonal. Kato: h_{0,2,v} = ||tau_v||_Q (d-th root, d=2).
import math, itertools, cypari2
pari=cypari2.Pari()
T=[(1,8,9),(1,48,49),(1,80,81),(1,224,225),(1,242,243),(5,27,32),(1,2400,2401),(1,4374,4375),(3,125,128),(1,512,513),
   (2,3**10*109,23**5),(7**3,3**10,2**11*29),(11**2,3**2*5**6*7**3,2**21*23),(1,63,64),(1,6655,6656),(17,64,81),(1,2**15,2**15+1),(3,13,16),(7,9,16),(1,26,27),
   (1,10**6,10**6+1),(1,3**20,3**20+1),(5**7,2**30,5**7+2**30),(101,2**40,2**40+101),(1234567,7654321,8888888),
   (2**10*3**3, 5**8*7, None),(1,2*3**7,5**4*7),(3**18*23*2269,17**3*29*31**8,2**10*5**2*7**15)]
def fix(t):
    a,b,c=t
    if c is None: c=a+b
    return a,b,c
def euclid(x):  # A2 form: Euclidean norm of projection to sum-zero plane
    m=sum(x)/3; return math.sqrt(sum((xi-m)**2 for xi in x))
def hilbert(x): return max(x)-min(x)
def weighted(w):
    # an arbitrary non-symmetric quadratic form on R^3/R(1,1,1): coordinates (x0-x2, x1-x2), Gram G
    G=[[2.0,0.7],[0.7,0.5]]
    def f(x):
        u=(x[0]-x[2],x[1]-x[2]); return math.sqrt(sum(G[i][j]*u[i]*u[j] for i in range(2) for j in range(2)))
    return f
NORMS={'A2':euclid,'Hilb':hilbert,'skew':weighted(0)}
def kappa(nm): return sum(nm(e) for e in [(1,0,0),(0,1,0),(0,0,1)])
def rad(n): return int(pari(f"factorback(factor({n})[,1])")) if n>1 else 1
print("kappa:",{k:round(kappa(f),4) for k,f in NORMS.items()})
print("a+b=c | log c | log rad | q | H_A2/k | H_Hilb/k | H_skew/k | Hfin_Hilb=log abc | max|H-k log c|/(k log2) | Frey: sum_p log p*|v_p(Dmin)-2 tau_p| (odd p)")
worst=0
for t in T:
    a,b,c=fix(t); assert a+b==c and math.gcd(a,b)==1
    abc=a*b*c; fac=pari(f"factor({abc})"); primes=[int(p) for p in fac[0]]
    lc=math.log(c); lr=math.log(rad(abc))
    out={}
    for k,nm in NORMS.items():
        H=nm((math.log(a),math.log(b),math.log(c)))
        for p in primes:
            tau=tuple(-int(pari(f"valuation({x},{p})"))*math.log(p) for x in (a,b,c))
            H+=nm(tau)
        out[k]=H
        worst=max(worst,abs(H-kappa(nm)*lc)/(kappa(nm)*math.log(2)))
    hfin=sum(hilbert(tuple(-int(pari(f"valuation({x},{p})"))*math.log(p) for x in (a,b,c))) for p in primes)
    E=pari(f"ellinit(ellminimalmodel(ellinit([0,{b-a},0,{-a*b},0])))"); D=abs(int(E[11]))
    dev=sum(math.log(p)*abs(int(pari(f"valuation({D},{p})"))-2*int(pari(f"valuation({abc},{p})"))) for p in primes if p>2)
    errs=max(abs(out[k]-kappa(NORMS[k])*lc)/(kappa(NORMS[k])*math.log(2)) for k in NORMS)
    print(f"{a}+{b}={c} | {lc:.3f} | {lr:.3f} | {lc/lr:.3f} | {out['A2']/kappa(euclid):.3f} | {out['Hilb']/3:.3f} | {out['skew']/kappa(NORMS['skew']):.3f} | {hfin:.3f} | {errs:.3f} | {dev:.3f}")
print("worst normalised error",round(worst,4))
