# Test "ruling-wise" lifts for H2: generators g_{b,k} = (b01 + 2 beta_b) (x) (e_{bk}01 + 2 lam_{bk}), e_{bk} basis of C_b.
# V2: beta and lam free. V1: beta = 0.
import random, sys, itertools
import h2
def solve_rows(rows):
    piv={}
    for row,rhs in rows:
        for p in sorted(piv,reverse=True):
            if row>>p&1: row^=piv[p][0]; rhs^=piv[p][1]
        if row==0:
            if rhs: return False
            continue
        piv[row.bit_length()-1]=(row,rhs)
    return True
def run(n,m,gens,use_beta=True):
    N=n*m
    Vb=h2.Basis(); Vlist=[]
    for b,c in gens:
        x=h2.outer(b,c,n,m)
        if Vb.add(x): Vlist.append(x)
    # C_b
    gensC=[]
    for b in range(1,1<<n):
        Cb=h2.Basis(); basis=[]
        for c in range(1,1<<m):
            if Vb.reduce(h2.outer(b,c,n,m))==0 and Cb.add(c): basis.append(c)
        for k,e in enumerate(basis): gensC.append((b,e))
    G=len(gensC)
    # unknown layout: beta_b : n bits at offset b*n ; lam_{g}: m bits at offset BOFF + g*m
    BOFF=(1<<n)*n
    # relations among generators
    vecs=[(i,h2.outer(b,e,n,m)) for i,(b,e) in enumerate(gensC)]
    piv={}; rels=[]
    for i,v in vecs:
        t=1<<i
        for p in sorted(piv,reverse=True):
            if v>>p&1: v^=piv[p][0]; t^=piv[p][1]
        if v: piv[v.bit_length()-1]=(v,t)
        else: rels.append(t)
    perp=h2.perp_basis(Vlist,N)
    rows=[]
    for r in rels:
        idx=[i for i in range(G) if r>>i&1]
        # integer sum of 0/1 lifts
        cnt=[0]*N
        for i in idx:
            x=h2.outer(*gensC[i],n,m)
            for p in range(N):
                if x>>p&1: cnt[p]+=1
        half=sum(((cnt[p]//2)&1)<<p for p in range(N))
        # linear part: sum beta_b (x) e + b (x) lam  -> must have psi(.)=psi(half) for psi in perp
        for psi in perp:
            row=0
            for i in idx:
                b,e=gensC[i]
                if use_beta:
                    for s in range(n):
                        # beta_b bit s contributes e_s (x) e
                        if bin(psi & h2.outer(1<<s,e,n,m)).count('1')&1: row^=1<<(b*n+s)
                for j in range(m):
                    if bin(psi & h2.outer(b,1<<j,n,m)).count('1')&1: row^=1<<(BOFF+i*m+j)
            rows.append((row,bin(psi&half).count('1')&1))
    return solve_rows(rows), len(rels)
if __name__=="__main__":
    import h2b_gen as Gn
    random.seed(int(sys.argv[1])); T=int(sys.argv[2]); shapes=eval(sys.argv[3])
    f1=f2=0; nt=0
    for t in range(T):
        n,m=random.choice(shapes)
        g=Gn.gen_struct(n,m)
        ok2,nr=run(n,m,g,True); ok1,_=run(n,m,g,False)
        nt+= nr>0
        if not ok2: f2+=1; print("V2 FAIL",n,m,g,flush=True)
        if not ok1: f1+=1
    print("tests",T,"with relations",nt,"V1 fails",f1,"V2 fails",f2)
