# Are dependencies among singular points spanned by "slab" dependencies (points whose coordinate in some factor lies in a <=2-dim subspace)?
import random, sys, itertools
from lines3 import singular
def tens(a,b,c,na,nb,nc):
    x=0
    for i in range(na):
        if a>>i&1:
            for j in range(nb):
                if b>>j&1: x|=c<<((i*nb+j)*nc)
    return x
def kernel(vecs):
    piv={}; ker=[]
    for idx,v in vecs:
        t=1<<idx
        for p in sorted(piv,reverse=True):
            if v>>p&1: v^=piv[p][0]; t^=piv[p][1]
        if v: piv[v.bit_length()-1]=(v,t)
        else: ker.append(t)
    return ker
def rank(vs):
    piv={}
    for g in vs:
        for p in sorted(piv,reverse=True):
            if g>>p&1: g^=piv[p]
        if g: piv[g.bit_length()-1]=g
    return len(piv)
def subspaces2(n):
    out=set()
    for x in range(1,1<<n):
        for y in range(1,1<<n):
            out.add(frozenset([x,y,x^y])-{0})
    return out
def test(P,na,nb,nc):
    S=[(a,b,c) for a in range(1,1<<na) for b in range(1,1<<nb) for c in range(1,1<<nc) if singular(P,a,b,c,na,nb,nc)]
    T=[(i,tens(*p,na,nb,nc)) for i,p in enumerate(S)]
    full=kernel(T)
    slabs=[]
    for f,n in ((0,na),(1,nb),(2,nc)):
        for U in subspaces2(n):
            sub=[(i,t) for i,t in T if S[i][f] in U]
            slabs+=kernel(sub)
    return len(S),len(full),rank(slabs), rank(slabs+full)
if __name__=="__main__":
    random.seed(int(sys.argv[1])); T=int(sys.argv[2]); bad=0; nt=0
    for t in range(T):
        na,nb,nc=random.choice([(3,3,3),(3,3,4),(3,4,4),(4,4,4)])
        if random.random()<.4:
            P=[[[1 if random.random()<random.choice([.3,.5]) else 0 for k in range(nc)] for j in range(nb)] for i in range(na)]
        else:
            P=[[[0]*nc for j in range(nb)] for i in range(na)]
            for _ in range(random.randint(1,5)):
                a,b,c=random.randrange(1,1<<na),random.randrange(1,1<<nb),random.randrange(1,1<<nc)
                for i in range(na):
                    for j in range(nb):
                        for k in range(nc):
                            P[i][j][k]^=(a>>i&1)&(b>>j&1)&(c>>k&1)
        s,fk,sk,bk=test(P,na,nb,nc)
        assert bk==fk
        if fk: nt+=1
        if sk<fk:
            bad+=1
            if bad<=3: print("NOT SLAB-GENERATED",na,nb,nc,P,s,fk,sk,flush=True)
    print("tests",T,"nontrivial",nt,"not slab-generated",bad)
