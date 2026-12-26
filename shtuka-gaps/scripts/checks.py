# Numerical checks for research/shtuka-gaps (pure Python + sympy primes)
import math, random
from sympy import primerange, factorint
random.seed(1)
out=[]
def P(*a):
    s=' '.join(str(x) for x in a); print(s); out.append(s)

# 1. Leinster/Kontsevich: (1 - x^p - (1-x)^p)/p == sum_{r<p} x^r/r  mod p, all x, odd p<100
bad=0
for p in primerange(3,100):
    for x in range(p):
        lhs=((1-x**p-(1-x)**p)//p)%p
        rhs=sum(pow(x,r,p)*pow(r,-1,p) for r in range(1,p))%p
        bad+= lhs!=rhs
P("1. 1.5-log identity, odd p<100, all residues: failures =",bad)

# 2. Fundamental equation of information (chain rule) mod p and over R
def Hp(x,p): return ((1-x**p-(1-x)**p)//p)%p
def H3p(xs,p):  # entropy mod p of a distribution given by integer reps summing to 1 mod p
    return ((1-sum(a**p for a in xs))//p)%p if (1-sum(a**p for a in xs))%p==0 else None
bad=0;n=0
for p in primerange(3,60):
    for _ in range(300):
        x=random.randrange(p); y=random.randrange(p)
        z=(1-x-y)%p
        xs=[x,y,z]
        # make integer reps sum exactly to 1
        reps=[x,y,1-x-y]
        lhs=((1-sum(a**p for a in reps))//p)%p
        # chain rule: H(x,y,z)=H(x,1-x)+(1-x)H(y/(1-x),z/(1-x)) when 1-x!=0
        if (1-x)%p==0: continue
        inv=pow((1-x)%p,-1,p); yy=(y*inv)%p
        rhs=(Hp(x,p)+(1-x)*Hp(yy,p))%p
        n+=1; bad+= lhs!=rhs
P("2a. chain rule mod p, odd p<60:",n,"cases, failures =",bad)
def H(x): return 0 if x in (0,1) else -x*math.log(x)-(1-x)*math.log(1-x)
mx=0
for _ in range(10000):
    x,y=sorted([random.random(),random.random()]); a,b=x,y-x
    lhs=-sum(t*math.log(t) for t in (a,b,1-a-b) if t>0)
    rhs=H(a)+(1-a)*H(b/(1-a))
    mx=max(mx,abs(lhs-rhs))
P("2b. chain rule over R, 10^4 random: max error = %.2e"%mx)

# 3. finite derivative of the flow at t=1 vs entropy
mx=0
for _ in range(1000):
    u=random.uniform(0.01,0.99); h=1e-6
    d=((u**(1+h)+(1-u)**(1+h))-(u**(1-h)+(1-u)**(1-h)))/(2*h)
    mx=max(mx,abs(d+H(u)))
P("3. d/dt[u^t+(1-u)^t] at t=1 + H(u): max error = %.2e"%mx)

# 4. KS zero divisor of an abc triple
def v(p,n):
    k=0
    while n%p==0: n//=p;k+=1
    return k
triples=[(1,8,9),(5,27,32),(1,48,49),(1,63,64),(1,80,81),(32,49,81),(4,121,125),(3,125,128),(1,242,243),(1,288,289),
         (1,4374,4375),(2,6436341,6436343),(1,5120,5121),(3,5**4*7**3-3,5**4*7**3),(7,3**10*109-7,3**10*109)]
triples=[(a,b,c) for a,b,c in triples if a+b==c and math.gcd(a,b)==1]
while len(triples)<60:
    c=random.randrange(10**3,10**7); a=random.randrange(1,c)
    if math.gcd(a,c)==1: triples.append((a,c-a,c))
okK=okD=0
for a,b,c in triples:
    f=factorint(a*b*c); s1=s2=0; good=True
    for l,e in f.items():
        if l==2: continue
        K=(c**l-a**l-b**l)//l if l<200 else None
        if K is None: good=False;break
        s1+=v(l,K)*math.log(l)
        d=[x for x in (a,b,c) if x%l==0][0]
        dl=(d-d**l)//l
        s2+=v(l,dl)*math.log(l)
    if not good: continue
    o=sum(e*math.log(l) for l,e in f.items() if l!=2); r=sum(math.log(l) for l in f if l!=2)
    okK+= abs(s1-o)<1e-9; okD+= abs(s2-(o-r))<1e-9
cnt=sum(1 for a,b,c in triples if max(factorint(a*b*c))<200)
P("4. at the legs (odd primes): v(K_l)=v_l(abc) holds in %d/%d triples; Fermat delta gives log(abc/rad) in %d/%d"%(okK,cnt,okD,cnt))

# 5. off-leg zeros of K_l (c^l = a^l + b^l mod l^2, l ∤ abc): mean count over triples vs sum 1/l
L=[5000,20000,50000]
ps=list(primerange(3,max(L)))
T=triples[:40]
for X in L:
    tot=0
    for a,b,c in T:
        for l in ps:
            if l>X: break
            if (a*b*c)%l==0: continue
            m=l*l
            if (pow(c,l,m)-pow(a,l,m)-pow(b,l,m))%m==0: tot+=1
    P("5. X=%d: mean off-leg zeros per triple = %.3f ; sum_{3<=l<X} 1/l = %.3f"%(X,tot/len(T),sum(1/l for l in ps if l<X)))

# 6. product formula for binom(c,a): log binom = sum_l carries_l * log l  (Kummer), and ~ c*H(a/c)
def carries(a,b,l):
    k=car=0
    while a or b or car:
        s=a%l+b%l+car; car=1 if s>=l else 0; k+=car; a//=l;b//=l
    return k
for a,b,c in [(1,8,9),(5,27,32),(32,49,81),(1,4374,4375),(1234,5678,6912)]:
    lb=math.lgamma(c+1)-math.lgamma(a+1)-math.lgamma(b+1)
    s=sum(carries(a,b,l)*math.log(l) for l in primerange(2,c+1))
    P("6. (%d,%d,%d): log C(c,a)=%.4f  sum carries*log l=%.4f  c*H(a/c)=%.4f  log c=%.3f"%(a,b,c,lb,s,c*H(a/c),math.log(c)))
open('checks-out.txt','w').write('\n'.join(out)+'\n')
