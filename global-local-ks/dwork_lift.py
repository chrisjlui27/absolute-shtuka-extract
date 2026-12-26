# Dwork/Deligne excellent Frobenius lift on the Legendre base, mod p^2.
# lambda(s) = 16 s prod ((1+s^{2n})/(1+s^{2n-1}))^8, s = q^{1/2}; phi(lambda) = lambda(s(lambda)^p).
# Output: g = (phi - lambda^p)/p mod p as a power series; then find m with H^m * g polynomial mod p.
import sys
def mul(a,b,D,M):
    r=[0]*D
    for i,x in enumerate(a):
        if x==0: continue
        for j in range(min(len(b),D-i)):
            r[i+j]=(r[i+j]+x*b[j])%M
    return r
def inv(a,D,M):
    # a[0] invertible
    r=[0]*D; i0=pow(a[0],-1,M); r[0]=i0
    for n in range(1,D):
        s=sum(a[k]*r[n-k] for k in range(1,min(n,len(a)-1)+1))%M
        r[n]=(-s*i0)%M
    return r
def powr(a,e,D,M):
    r=[1]+[0]*(D-1); b=a[:]
    while e:
        if e&1: r=mul(r,b,D,M)
        b=mul(b,b,D,M); e>>=1
    return r
def lam_of_s(D,M):
    num=[1]+[0]*(D-1); den=[1]+[0]*(D-1)
    for n in range(1,D):
        if 2*n<D:
            t=[0]*D; t[0]=1; t[2*n]=1; num=mul(num,t,D,M)
        if 2*n-1<D:
            t=[0]*D; t[0]=1; t[2*n-1]=1; den=mul(den,t,D,M)
    f=mul(num,inv(den,D,M),D,M); f=powr(f,8,D,M)
    return [0]+[(16*x)%M for x in f[:D-1]]
def compose(f,g,D,M):  # f(g), g[0]=0
    r=[0]*D; pw=[1]+[0]*(D-1)
    for k in range(len(f)):
        if k>0: pw=mul(pw,g,D,M)
        if f[k]: r=[(r[i]+f[k]*pw[i])%M for i in range(D)]
    return r
def revert(f,D,M):  # inverse series of f (f[0]=0,f[1] unit)
    # Lagrange via Newton-free iteration: g = (x - (f(g)-f1 g))/f1
    i1=pow(f[1],-1,M); g=[0,i1]+[0]*(D-2)
    for it in range(D):
        fg=compose(f,g,D,M)
        err=[(fg[i]-(1 if i==1 else 0))%M for i in range(D)]
        if not any(err): break
        g=[(g[i]-err[i]*i1)%M for i in range(D)]
    return g
def hasse(p):
    from math import comb
    m=(p-1)//2
    return [comb(m,i)**2 % p for i in range(m+1)]
if __name__=="__main__":
    p=int(sys.argv[1]); D=int(sys.argv[2]) if len(sys.argv)>2 else 12*p
    M=p*p
    L=lam_of_s(D,M)
    S=revert(L,D,M)            # s(lambda)
    Sp=powr(S,p,D,M)           # s^p as series in lambda
    phi=compose(L,Sp,D,M)      # lambda(s^p)
    lp=[0]*D; lp[p]=1
    diff=[(phi[i]-lp[i])%M for i in range(D)]
    assert all(x%p==0 for x in diff), "phi != lambda^p mod p"
    g=[(x//p)%p for x in diff]
    H=hasse(p)
    found=None
    for m in range(1,2*p+2):
        Hm=powr(H+[0]*(D-len(H)),m,D,p)
        P=mul(Hm,g,D,p)
        last=max([i for i in range(D) if P[i]]+[-1])
        if last< D-3*p:
            found=(m,P[:last+1]); break
    print("p",p,"D",D)
    if found:
        m,P=found
        print("g = P/H^m with m=",m,"deg P=",len(P)-1)
        print("P coeffs mod p:",P)
        # evaluate g at legs: lambda=0 -> P(0)/H(0)^m ; lambda=1 ; check leg-1 log condition later
        ev=lambda poly,x: sum(c*pow(x,i,p) for i,c in enumerate(poly))%p
        print("H(1) mod p =",ev(H,1))
        import json; json.dump({"p":p,"m":m,"P":P,"H":H},open(f"dwork_g_p{p}.json","w"))
    else:
        print("no rational form found up to m=",2*p+1)
