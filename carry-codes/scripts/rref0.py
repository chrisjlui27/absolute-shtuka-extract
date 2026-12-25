import random, itertools, h2, h2b_gen as G, sys
def rref(vecs):
    piv={}
    for g in vecs:
        for p in sorted(piv,reverse=True):
            if g>>p&1: g^=piv[p]
        if g:
            p=g.bit_length()-1
            for q in list(piv):
                if piv[q]>>p&1: piv[q]^=g
            piv[p]=g
    return [piv[p] for p in sorted(piv)]
def check0(n,m,gens):
    N=n*m
    basis=rref([h2.outer(b,c,n,m) for b,c in gens])
    Vb=h2.Basis()
    for v in basis: Vb.add(v)
    bad=0;tot=0
    for b in range(1,1<<n):
        for c in range(1,1<<m):
            x=h2.outer(b,c,n,m)
            if Vb.reduce(x): continue
            tot+=1
            I=h2.coords(x,basis); idx=[k for k in range(len(basis)) if I>>k&1]
            e2=0
            for k,l in itertools.combinations(idx,2): e2^=basis[k]&basis[l]
            # e2 in Tan_x + V ?
            T=h2.Basis()
            for v in basis: T.add(v)
            for i in range(n): T.add(h2.outer(1<<i,c,n,m))
            for j in range(m): T.add(h2.outer(b,1<<j,n,m))
            if T.reduce(e2): bad+=1
    return bad,tot
random.seed(int(sys.argv[1]))
fb=0
for t in range(300):
    n,m=random.choice([(3,3),(4,4),(5,5)])
    g=G.gen_struct(n,m)
    bad,tot=check0(n,m,g)
    if bad: fb+=1
print("rref-01 lift fails on",fb,"/300")
