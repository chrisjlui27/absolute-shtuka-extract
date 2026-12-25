# Part 1: Jordan type of l = x+y on A_N (x) A_N over F_p (modular Clebsch-Gordan),
# vs R2 colength / Han gap and R1 block q.
import numpy as np, math, sys
def rank_mod_p(M,p):
    M=M.copy()%p; r=0; rows,cols=M.shape
    for c in range(cols):
        piv=None
        for i in range(r,rows):
            if M[i,c]%p: piv=i;break
        if piv is None: continue
        M[[r,piv]]=M[[piv,r]]
        inv=pow(int(M[r,c]),-1,p); M[r]=(M[r]*inv)%p
        for i in range(rows):
            if i!=r and M[i,c]: M[i]=(M[i]-M[i,c]*M[r])%p
        r+=1
        if r==rows: break
    return r
def ell_matrix(N,p):
    n=N*N; L=np.zeros((n,n),dtype=np.int64)
    for i in range(N):
        for j in range(N):
            src=i*N+j
            if i+1<N: L[(i+1)*N+j,src]+=1
            if j+1<N: L[i*N+j+1,src]+=1
    return L%p
def jordan_type(N,p):
    L=ell_matrix(N,p); n=N*N
    ranks=[n]; P=np.eye(n,dtype=np.int64)
    while ranks[-1]>0:
        P=(L@P)%p; ranks.append(rank_mod_p(P,p))
    # number of blocks of size >= s = rank(L^{s-1}) - rank(L^s)
    ge=[ranks[s-1]-ranks[s] for s in range(1,len(ranks))]
    lam=[]
    for s in range(1,len(ge)+1):
        cnt=ge[s-1]-(ge[s] if s<len(ge) else 0)
        lam+= [s]*cnt
    return sorted(lam,reverse=True), ranks
def vp(n,p):
    v=0
    while n%p==0: n//=p; v+=1
    return v
out=[]
for p in [2,3,5,7]:
    for N in range(1,19):
        lam,ranks=jordan_type(N,p)
        col=sum(min(l,N) for l in lam)
        d2=4*col-3*N*N; d=int(round(math.sqrt(max(d2,0))))
        q=p**vp(N,p)
        g=0
        for l in lam: g=math.gcd(g,l)
        gq=p**vp(g,p) if g else 0
        nb=len(lam)
        out.append((p,N,q,gq,nb,d,lam))
        print(f"p={p} N={N:2d} q={q:2d} p-part(gcd blocks)={gq:2d} #blocks={nb:2d} gap={d:2d} type={lam}")
