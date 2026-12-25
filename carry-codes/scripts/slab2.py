import random,sys
from slab import *
def sub_dim(n,d):
    # all subspaces of dim<=d as sets of nonzero vectors
    out=set()
    for gens in itertools.product(range(1<<n),repeat=d):
        S=set()
        for mask in range(1<<d):
            v=0
            for i in range(d):
                if mask>>i&1: v^=gens[i]
            S.add(v)
        out.add(frozenset(S-{0}))
    return out
def test2(P,na,nb,nc):
    S=[(a,b,c) for a in range(1,1<<na) for b in range(1,1<<nb) for c in range(1,1<<nc) if singular(P,a,b,c,na,nb,nc)]
    T=[(i,tens(*p,na,nb,nc)) for i,p in enumerate(S)]
    full=kernel(T)
    res={}
    for d in (1,2):
        sl=[]
        for f,n in ((0,na),(1,nb),(2,nc)):
            for U in sub_dim(n,d):
                sl+=kernel([(i,t) for i,t in T if S[i][f] in U])
        res[d]=rank(sl)
    return len(S),len(full),res[1],res[2]
if __name__=='__main__':
    random.seed(int(sys.argv[1])); T=int(sys.argv[2])
    shapes=eval(sys.argv[3]) if len(sys.argv)>3 else [(4,4,4)]
    st={'nt':0,'not1':0,'not2':0}
    for t in range(T):
        na,nb,nc=random.choice(shapes)
        P=[[[0]*nc for j in range(nb)] for i in range(na)]
        for _ in range(random.randint(1,6)):
            a,b,c=random.randrange(1,1<<na),random.randrange(1,1<<nb),random.randrange(1,1<<nc)
            for i in range(na):
                for j in range(nb):
                    for k in range(nc):
                        P[i][j][k]^=(a>>i&1)&(b>>j&1)&(c>>k&1)
        if random.random()<.5:
            for _ in range(random.randint(1,4)):
                P[random.randrange(na)][random.randrange(nb)][random.randrange(nc)]^=1
        s,fk,r1,r2=test2(P,na,nb,nc)
        if fk: st['nt']+=1
        if r1<fk: st['not1']+=1
        if r2<fk:
            st['not2']+=1; print("NOT 2-SLAB",na,nb,nc,P,s,fk,r1,r2,flush=True)
    print(st)
    
