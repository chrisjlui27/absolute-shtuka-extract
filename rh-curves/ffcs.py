# Function-field checks for the eighth-clause RH route (throwaway).
import itertools, random, cmath, math
import numpy as np
random.seed(1)

def fp2(p):
    # F_{p^2} = F_p[i]/(i^2 - n), n a non-residue
    n = next(a for a in range(2,p) if pow(a,(p-1)//2,p)==p-1)
    els = [(a,b) for a in range(p) for b in range(p)]
    mul = lambda x,y: ((x[0]*y[0]+n*x[1]*y[1])%p, (x[0]*y[1]+x[1]*y[0])%p)
    add = lambda x,y: ((x[0]+y[0])%p,(x[1]+y[1])%p)
    def pw(x,k):
        r=(1,0)
        while k:
            if k&1: r=mul(r,x)
            x=mul(x,x); k>>=1
        return r
    def chi(x):
        if x==(0,0): return 0
        return 1 if pw(x,(p*p-1)//2)==(1,0) else -1
    return els, mul, add, chi

def counts(p, coeffs):  # y^2 = f(x), deg f = 5 -> genus 2, one point at infinity
    f = lambda x: sum(c*x**k for k,c in enumerate(coeffs)) % p
    chi1 = lambda a: 0 if a==0 else (1 if pow(a,(p-1)//2,p)==1 else -1)
    S1 = sum(chi1(f(x)) for x in range(p))
    els, mul, add, chi = fp2(p)
    def F2(x):
        r=(0,0); xp=(1,0)
        for c in coeffs:
            r=add(r,((c*xp[0])%p,(c*xp[1])%p)); xp=mul(xp,x)
        return r
    S2 = sum(chi(F2(x)) for x in els)
    return S1, S2

def lpoly(p, S1, S2, g=2):
    # N_e = p^e + 1 + S_e ; a_e := -S_e = sum alpha^e
    s1, s2 = -S1, -S2
    e1 = s1; e2 = (e1*s1 - s2)/2
    # L(T) = 1 - e1 T + e2 T^2 - p e1 T^3 + p^2 T^4  (reciprocal roots alpha)
    roots = np.roots([1, -e1, e2, -p*e1, p*p])
    return roots

def Ne(p, alphas, e, sign=1):
    return p**e + 1 - sum((sign*a)**e for a in alphas).real

out=[]
for p, coeffs in [(7,[1,1,0,0,0,1]),(11,[1,1,0,0,0,1]),(13,[3,0,1,0,0,1]),(17,[1,2,0,1,0,1])]:
    S1,S2 = counts(p,coeffs); al = lpoly(p,S1,S2); g=2
    mods = [abs(a)/math.sqrt(p) for a in al]
    out.append(f"p={p} f={coeffs}: N1={p+1+S1}, N2={p*p+1+S2}, |alpha|/sqrt p = {[round(m,6) for m in mods]}")
    # FF Castelnuovo-Severi for primes with a >= 0 on r=0..R:  B_count <= d1 d2 + (g-1) sum a_r^2 q^r
    worst = -1e18; wtw = -1e18
    for trial in range(2000):
        R = random.randint(1,6)
        a = [random.random()*random.choice([0,1]) * p**(-r/2) for r in range(R+1)]
        d1 = sum(a); d2 = sum(a[r]*p**r for r in range(R+1))
        B = sum(a[r]*a[s]*p**s*Ne(p,al,r-s) for r in range(R+1) for s in range(r))
        err = (g-1)*sum(a[r]**2*p**r for r in range(R+1))
        lhs, rhs = B, d1*d2+err
        # predicted slack = (1/2) sum_i |sum_r b_r beta_i^r|^2 with b_r = a_r p^{r/2}
        b=[a[r]*p**(r/2) for r in range(R+1)]
        slack = 0.5*sum(abs(sum(b[r]*(x/math.sqrt(p))**r for r in range(R+1)))**2 for x in al)
        worst = max(worst, abs((rhs-lhs)-slack)/max(1,rhs))
        # twisted (sigma = hyperelliptic involution): N'_e uses -alpha
        Bt = sum(a[r]*a[s]*p**s*Ne(p,al,r-s,-1) for r in range(R+1) for s in range(r))
        wtw = max(wtw, (Bt-rhs)/max(1,rhs))
    out.append(f"   CS (a>=0, 2000 trials): max |(rhs-lhs) - (1/2)sum|B(beta)|^2| / rhs = {worst:.2e}; twisted CS max violation = {wtw:.2e} (<=0 means holds)")
    # sharp one-sided constant via b on {0,1}: N1 - q - 1 <= 2g sqrt q, and Bombieri: twist upper => lower
    N1 = p+1+S1; N1t = p+1-S1
    out.append(f"   upper: N1-q-1={S1} <= 2g sqrt q={2*g*math.sqrt(p):.3f}; twist: N1'-q-1={-S1} <= {2*g*math.sqrt(p):.3f}; N1+N1'={N1+N1t}=2(q+1)={2*(p+1)}")

# fake Weil numbers: q=16, alpha = 8, 2 (g=1). One-sided CS with a>=0 holds; twisted CS fails.
q=16; al=[8,2]; g=1
viol=-1e18; violt=-1e18
for trial in range(3000):
    R=random.randint(1,5); a=[random.random()*q**(-r/2) for r in range(R+1)]
    d1=sum(a); d2=sum(a[r]*q**r for r in range(R+1)); err=(g-1)*sum(a[r]**2*q**r for r in range(R+1))
    N=lambda e,s=1: q**e+1-sum((s*x)**e for x in al)
    B=sum(a[r]*a[s]*q**s*N(r-s) for r in range(R+1) for s in range(r))
    Bt=sum(a[r]*a[s]*q**s*N(r-s,-1) for r in range(R+1) for s in range(r))
    viol=max(viol,B-(d1*d2+err)); violt=max(violt,Bt-(d1*d2+err))
out.append(f"fake q=16 alpha=(8,2): untwisted one-sided CS max(lhs-rhs)={viol:.3f} (<=0: not detected); twisted max(lhs-rhs)={violt:.3f} (>0: detected)")
print("\n".join(out))
