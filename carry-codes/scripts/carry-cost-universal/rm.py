import numpy as np, itertools, sys, time
from gf2np import *
def monos(n,r): return [S for k in range(r+1) for S in itertools.combinations(range(n),k)]
def rm_family(n,rs):
    Ms=[monos(n,r) for r in rs]
    dims=[len(M) for M in Ms]
    pts=list(itertools.product([0,1],repeat=n))
    vecs=[[np.array([int(all(x[i] for i in S)) for S in M],dtype=np.uint8) for x in pts] for M in Ms]
    return Ms,dims,pts,vecs
def analyze(n,rs,verbose=True):
    t=time.time()
    Ms,d,pts,vecs=rm_family(n,rs)
    D=d[0]*d[1]*d[2]
    gens=[]
    T=np.zeros(D,dtype=np.int64)
    for xi in range(len(pts)):
        a,b,c=vecs[0][xi],vecs[1][xi],vecs[2][xi]
        u=np.einsum('i,j,k->ijk',a,b,c).reshape(-1)
        T+=u
        for s in range(d[0]):
            g=np.zeros(d[0],np.uint8); g[s]=1; gens.append(np.einsum('i,j,k->ijk',g,b,c).reshape(-1))
        for s in range(d[1]):
            g=np.zeros(d[1],np.uint8); g[s]=1; gens.append(np.einsum('i,j,k->ijk',a,g,c).reshape(-1))
        for s in range(d[2]):
            g=np.zeros(d[2],np.uint8); g[s]=1; gens.append(np.einsum('i,j,k->ijk',a,b,g).reshape(-1))
    assert (T%2==0).all()
    E=((T//2)%2).astype(np.uint8)
    G=pack(np.array(gens,dtype=np.uint8),D)
    Mr,piv=echelon(G,D)
    e=pack(E[None,:],D)[0]
    res=reduce_vec(Mr,piv,e)
    inT=not res.any()
    if verbose: print(f"n={n} r={rs} dims={d} m={len(pts)} D={D} dimTan={len(piv)} codim={D-len(piv)} E_in_Tan={inT} ({time.time()-t:.1f}s)",flush=True)
    return Ms,d,pts,vecs,Mr,piv,E,inT
if __name__=="__main__":
    n=int(sys.argv[1]); rs=tuple(int(a) for a in sys.argv[2:5])
    analyze(n,rs)
