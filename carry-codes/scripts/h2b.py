import random, sys, itertools, h2
def rand_sub(n,k):
    # random k-dim subspace of F2^n: list of all nonzero vectors
    B=[random.randrange(1,1<<n) for _ in range(k)]
    S=set()
    for mask in range(1,1<<k):
        v=0
        for i in range(k):
            if mask>>i&1: v^=B[i]
        if v: S.add(v)
    return list(S)
def gen_struct(n,m):
    mode=random.randrange(5)
    gens=[]
    if mode==0:  # sum of a few U_i (x) W_i
        for _ in range(random.randint(2,4)):
            U=rand_sub(n,random.randint(1,3)); W=rand_sub(m,random.randint(1,3))
            gens+= [(u,w) for u in U for w in W]
    elif mode==1: # graph of linear map: b (x) A b  plus extras
        A=[random.randrange(0,1<<m) for _ in range(n)]
        def app(b):
            r=0
            for i in range(n):
                if b>>i&1: r^=A[i]
            return r
        gens=[(b,app(b)) for b in range(1,1<<n) if app(b)]
        gens+=[(random.randrange(1,1<<n),random.randrange(1,1<<m)) for _ in range(random.randint(0,3))]
    elif mode==2: # b (x) c with c = quadratic map of b
        Q=[[random.randrange(0,1<<m) for j in range(n)] for i in range(n)]
        def q(b):
            r=0
            for i in range(n):
                for j in range(i,n):
                    if b>>i&1 and b>>j&1: r^=Q[i][j]
            return r
        bs=random.sample(range(1,1<<n),min((1<<n)-1,random.randint(3,10)))
        gens=[(b,q(b)) for b in bs if q(b)]
    elif mode==3: # weight patterns: b,c of small weight
        gens=[(random.choice([1<<random.randrange(n),(1<<random.randrange(n))|(1<<random.randrange(n))]),random.randrange(1,1<<m)) for _ in range(random.randint(4,12))]
        gens=[(b,c) for b,c in gens if b]
    else: # Fano-like: functionals
        k=3
        pts=list(range(1,1<<k))
        # matrices diag-ish: b=e_p for point p, c = indicator of lines through... random incidence
        gens=[(random.randrange(1,1<<n),random.randrange(1,1<<m)) for _ in range(random.randint(n,2*n+m))]
    if not gens: gens=[(1,1)]
    return gens
seed=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(seed)
fails=0; extra=[]
shapes=[(3,3),(3,4),(4,4),(4,5),(5,5),(5,6),(6,6),(4,7),(7,7)]
for t in range(T):
    n,m=random.choice(shapes)
    gens=gen_struct(n,m)
    ok,d,no=h2.test(n,m,gens)
    extra.append(no-d)
    if not ok:
        fails+=1; print("FAIL",n,m,gens,flush=True)
print("tests",T,"fails",fails,"max extra",max(extra),"avg",sum(extra)/len(extra))
