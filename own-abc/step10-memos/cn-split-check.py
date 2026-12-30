# Machine check of the release splitting (mvPolynomialGtBit) for small cases.
import itertools, sys
from fractions import Fraction
import sympy as sp
X=sp.symbols('X')
def H(r,b):
    # H_r(b) via generating function t(1+t)^r/(1+X^2 t)^(r+1)
    t=sp.symbols('t')
    g=sp.series(t*(1+t)**r/(1+X**2*t)**(r+1),t,0,b+1).removeO()
    return sp.expand(g.coeff(t,b))
def Hrec(r,b,memo={}):
    if (r,b) in memo: return memo[(r,b)]
    if b==0: v=0
    elif r==0: v=(1 if b-1==0 else 0)-X**2*Hrec(0,b-1)
    else: v=Hrec(r-1,b)+Hrec(r-1,b-1)-X**2*Hrec(r,b-1)
    v=sp.expand(v); memo[(r,b)]=v; return v
# 1. H recurrence = generating function
for r in range(4):
    for b in range(6):
        assert sp.expand(H(r,b)-Hrec(r,b))==0
# 2. full identity: sum over ALL r (truncate at r<N) agrees with delta X^{2a+1} mod X^{2N+1}
N=5
for a in range(5):
    for b in range(5):
        s=sum((1-X**2)*Hrec(r,a+1)*X**(2*r+1)*Hrec(r,b+1) for r in range(N))
        d=sp.expand((X**(2*a+1) if a==b else 0)-s)
        low=min([m[0] for m in sp.Poly(d,X).monoms()] ) if d!=0 else 10**9
        assert low>=2*N+1,(a,b,low)
print("identity ok: error starts at X^(2N+1) or later")
def parts(n,m,l):
    return [S for S in itertools.product(range(m+1),repeat=n) if sum(S[r]*(2*r+1) for r in range(n))==m and sum(S)==l]
n,m,l,n2,m2,l2=[int(v) for v in sys.argv[1:7]]
P1=parts(n,m,l); P2=parts(n2,m2,l2)
print("P1",P1,"P2",P2)
idx=[(s,('L',a)) for s in (0,1) for a in range(n)]+[(s,('R',b)) for s in (0,1) for b in range(n2)]
u=lambda p: 2*p[1]+1 if p[0]=='L' else 2*p[1]+2
w=lambda p: 2*p[1]+1 if p[0]=='L' else 2*p[1]
def sig(p,q):
    if p[0]=='L' and q[0]=='L': return X**(2*p[1]+1) if p==q else 0
    if p[0]=='L': return X**(2*p[1]+1)*Hrec(p[1],q[1]+1)
    if q[0]=='L': return (1-X**2)*Hrec(q[1],p[1]+1)*X**(2*q[1]+1)
    return X**(2*p[1]+1) if p==q else 0
def refl(f,N):
    f=sp.expand(f)
    if f==0: return 0
    P=sp.Poly(f,X); assert P.degree()<=N
    return sp.expand(sum(c*X**(N-k[0]) for k,c in zip(P.monoms(),P.coeffs())))
def M(c,cp):
    (s,p),(t,q)=c,cp
    if s==t:
        if (p[0]=='R')==(q[0]=='R'): return 0
        return refl(sig(p,q),u(p)+w(q))
    return sig(p,q)
K=len(idx)
Mat=[[sp.expand(M(c,cp)) for cp in idx] for c in idx]
A=[(x1,x2,x3,x4) for x1 in P1 for x2 in P1 for x3 in P2 for x4 in P2]
def Ivec(t,x,y):
    v=[]
    for (s,p) in idx:
        z=y if s==1 else x
        if p[0]=='L': S=z[0] if s==t else z[1]
        else: S=z[2] if s==t else z[3]
        v.append(S[p[1]])
    return tuple(v)
from collections import defaultdict
def pl(e):
    if e==0: return [0]
    return [int(c) for c in sp.Poly(e,X).all_coeffs()[::-1]]
ML=[[pl(e) for e in row] for row in Mat]
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
def padd(a,b):
    if len(a)<len(b): a,b=b,a
    a=a[:]
    for i,y in enumerate(b): a[i]+=y
    return a
def symrow_fast(I):
    poly={tuple([0]*K):[1]}
    for c in range(K):
        for _ in range(I[c]):
            new={}
            for mono,co in poly.items():
                for cp in range(K):
                    e=ML[c][cp]
                    if not any(e): continue
                    mm=list(mono); mm[cp]+=1; mm=tuple(mm)
                    new[mm]=padd(new.get(mm,[0]),pmul(co,e))
            poly=new
    return poly
def symrow(I):
    poly={tuple([0]*K):sp.Integer(1)}
    for c in range(K):
        for _ in range(I[c]):
            new=defaultdict(lambda:sp.Integer(0))
            for mono,co in poly.items():
                for cp in range(K):
                    e=Mat[c][cp]
                    if e==0: continue
                    mm=list(mono); mm[cp]+=1
                    new[tuple(mm)]+=co*e
            poly={k:sp.expand(v) for k,v in new.items() if sp.expand(v)!=0}
    return poly
D=4*(m+m2)
cache={}
Psi={}
for x in A:
    for y in A:
        I=Ivec(0,x,y); J=Ivec(1,x,y)
        if I not in cache: cache[I]=symrow_fast(I)
        e=cache[I].get(J,[0])
        while len(e)>1 and e[-1]==0: e=e[:-1]
        Psi[(x,y)]=e
        assert len(Psi[(x,y)])<=D+1
# property 1: sum of coefficients = identity
for x in A:
    for y in A:
        assert sum(Psi[(x,y)])==(1 if x==y else 0),(x,y,Psi[(x,y)])
print("sum_j Psi_j = identity on A, |A| =",len(A))
co=lambda x,y,j: Psi[(x,y)][j] if j<len(Psi[(x,y)]) else 0
ranks=[]
for j in range(D+1):
    r1=sp.Matrix([[co(x,y,j) for y in A] for x in A]).rank()
    r2=sp.Matrix([[co((x[0],x[1],y[2],y[3]),(y[0],y[1],x[2],x[3]),j) for y in A] for x in A]).rank()
    # note: partial transpose as in the Lean: Psi_j((x.1,y.2),(y.1,x.2))
    ranks.append((j,r1,r2))
print("j, rank across x|y, rank across partial transpose:")
for t in ranks:
    if t[1] or t[2]: print(t)
