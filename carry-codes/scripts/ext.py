import random, gl, sys
def sample_solution(piv,nv):
    # piv: pivot->(row,rhs) reduced; free vars random
    x=0
    free=[v for v in range(nv) if v not in piv]
    for v in free:
        if random.random()<.5: x|=1<<v
    for p,(row,rhs) in piv.items():
        val=rhs ^ (bin((row&~(1<<p))&x).count('1')%2)
        if val: x|=1<<p
    return x
def structP(r,n,m):
    k=random.randint(1,4); P=[[[0]*m for i in range(n)] for s in range(r)]
    mode=random.random()
    for _ in range(k):
        u=[random.randint(0,1) for _ in range(r)]; a=[random.randint(0,1) for _ in range(n)]; b=[random.randint(0,1) for _ in range(m)]
        for s in range(r):
            for i in range(n):
                for j in range(m): P[s][i][j]^=u[s]&a[i]&b[j]
    if mode<.5:
        for _ in range(random.randint(0,3)):
            s,i,j=random.randrange(r),random.randrange(n),random.randrange(m); P[s][i][j]^=1
    return P
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
shapes=[(2,3,3),(3,3,3),(3,3,4),(3,4,4),(4,3,3),(4,4,4)]
fails=0;tests=0;nontriv=0
for t in range(int(sys.argv[2]) if len(sys.argv)>2 else 400):
    r,n,m=random.choice(shapes)
    P=structP(r,n,m) if random.random()<.7 else gl.randP(r,n,m,random.choice([.2,.5]))
    Pp=P[:r-1]
    nvp=(r-1)*n*m; nv=r*n*m
    rowsF=gl.conditions(P,n,m,r); G=gl.solve(rowsF,nv)
    rowsp=gl.conditions(Pp,n,m,r-1); Gp=gl.solve(rowsp,nvp)
    assert G is not None and Gp is not None
    for k in range(8):
        bp=sample_solution(Gp,nvp)
        # fix beta' : add unit rows
        rows=rowsF+[(1<<v,(bp>>v)&1) for v in range(nvp)]
        tests+=1
        if gl.solve(rows,nv) is None:
            fails+=1
            if fails<4: print("NONEXT",r,n,m,P)
print("tests",tests,"nonextendable",fails)
