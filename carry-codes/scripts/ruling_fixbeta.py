import random, sys, h2, ruling
import h2b_gen as Gn
# n=3, beta_{e_u} = 1+e_u (complement), other beta_b = 0 ; solve only for lambda
def run_fixed(n,m,gens,beta):
    N=n*m
    Vb=h2.Basis(); Vlist=[]
    for b,c in gens:
        x=h2.outer(b,c,n,m)
        if Vb.add(x): Vlist.append(x)
    gensC=[]
    for b in range(1,1<<n):
        Cb=h2.Basis(); basis=[]
        for c in range(1,1<<m):
            if Vb.reduce(h2.outer(b,c,n,m))==0 and Cb.add(c): basis.append(c)
        for e in basis: gensC.append((b,e))
    G=len(gensC)
    vecs=[(i,h2.outer(b,e,n,m)) for i,(b,e) in enumerate(gensC)]
    piv={}; rels=[]
    for i,v in vecs:
        t=1<<i
        for p in sorted(piv,reverse=True):
            if v>>p&1: v^=piv[p][0]; t^=piv[p][1]
        if v: piv[v.bit_length()-1]=(v,t)
        else: rels.append(t)
    perp=h2.perp_basis(Vlist,N); rows=[]
    for r in rels:
        idx=[i for i in range(G) if r>>i&1]
        cnt=[0]*N
        for i in idx:
            x=h2.outer(*gensC[i],n,m)
            for p in range(N):
                if x>>p&1: cnt[p]+=1
        half=sum(((cnt[p]//2)&1)<<p for p in range(N))
        fixed=0
        for i in idx:
            b,e=gensC[i]
            if beta.get(b,0): fixed^=h2.outer(beta[b],e,n,m)
        target=half^fixed
        for psi in perp:
            row=0
            for i in idx:
                b,e=gensC[i]
                for j in range(m):
                    if bin(psi & h2.outer(b,1<<j,n,m)).count('1')&1: row^=1<<(i*m+j)
            rows.append((row,bin(psi&target).count('1')&1))
    return ruling.solve_rows(rows)
random.seed(int(sys.argv[1])); T=int(sys.argv[2])
beta={1:6,2:5,4:3}
f=0
for t in range(T):
    m=random.choice([3,4,5,6]); g=Gn.gen_struct(3,m)
    if not run_fixed(3,m,g,beta): f+=1
print("fixed-beta fails",f,"/",T)
