import numpy as np, itertools, random, sys
l=3
AG23=np.array([[1]+list(v) for v in itertools.product(range(3),repeat=2)]).T
def ech(M):
    """row echelon mod l; returns (R, pivots)"""
    M=M.copy()%l; R,C=M.shape; r=0; piv=[]
    for c in range(C):
        nz=np.nonzero(M[r:,c])[0]
        if nz.size==0: continue
        p=r+nz[0]; M[[r,p]]=M[[p,r]]
        M[r]=(M[r]*pow(int(M[r,c]),-1,l))%l
        rows=np.nonzero(M[:,c])[0]; rows=rows[rows!=r]
        if rows.size: M[rows]=(M[rows]-np.outer(M[rows,c],M[r]))%l
        piv.append(c); r+=1
        if r==R: break
    return M[:r],piv
def reduce(Rm,piv,v):
    v=v.copy()%l
    for i,c in enumerate(piv):
        if v[c]: v=(v-v[c]*Rm[i])%l
    return v
def nullspace(M):
    """basis of {k : k M = 0} (left kernel) mod l"""
    R,C=M.shape
    A=np.concatenate([M%l,np.eye(R,dtype=np.int64)],1)
    E,piv=ech(A)
    return [row[C:] for row,p in zip(E,piv) if p>=C] + [] , E, piv
def singular_points(A,maxw=2):
    r,n=A.shape; pts=[]
    for x in itertools.product(range(l),repeat=r):
        x=np.array(x)
        if not x.any(): continue
        H=[p for p in range(n) if (x@A[:,p])%l==0]
        vecs=[]
        for w in range(1,maxw+1):
            for S in itertools.combinations(H,w):
                for vals in itertools.product(range(1,l),repeat=w):
                    v=np.zeros(n,np.int64); v[list(S)]=vals; vecs.append(v)
        for y in vecs:
            for z in vecs:
                if ((A*(y*z)).sum(1)%l).any(): continue
                pts.append((x,y.copy(),z.copy()))
    return pts
def tens(u): return np.einsum('i,j,k->ijk',*u).reshape(-1)
def carryE(S):
    T=sum(tens(u) for u in S)   # digit lifts 0..l-1 as integers
    assert (T%l==0).all(); return (T//l)%l
def tan(S,d):
    G=[]
    for x,y,z in S:
        for s in range(d[0]): g=np.zeros(d[0],np.int64); g[s]=1; G.append(tens((g,y,z)))
        for s in range(d[1]): g=np.zeros(d[1],np.int64); g[s]=1; G.append(tens((x,g,z)))
        for s in range(d[2]): g=np.zeros(d[2],np.int64); g[s]=1; G.append(tens((x,y,g)))
    return np.array(G)
def obstructed(S,d):
    Rm,piv=ech(tan(S,d)); E=carryE(S); res=reduce(Rm,piv,E)
    return res.any(), Rm, piv, E
