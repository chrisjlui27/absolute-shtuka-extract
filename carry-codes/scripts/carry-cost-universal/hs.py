# h(S) = dim (span{u_i∘u_j}+Tan)/Tan, in given basis
import numpy as np, sys, random
from gf2np import *
from configs import fano, dsum, cancel
def tens(a,b,c,d):
    A=np.array([(a>>s)&1 for s in range(d[0])],np.uint8);B=np.array([(b>>s)&1 for s in range(d[1])],np.uint8);C=np.array([(c>>s)&1 for s in range(d[2])],np.uint8)
    return np.einsum('i,j,k->ijk',A,B,C).reshape(-1)
def tan_gens(P,d):
    G=[]
    for a,b,c in P:
        for s in range(d[0]): G.append(tens(1<<s,b,c,d))
        for s in range(d[1]): G.append(tens(a,1<<s,c,d))
        for s in range(d[2]): G.append(tens(a,b,1<<s,d))
    return G
def carryE(P,d):
    T=sum(tens(a,b,c,d).astype(np.int64) for a,b,c in P); assert (T%2==0).all(); return ((T//2)%2).astype(np.uint8)
def stats(P,d,name):
    D=d[0]*d[1]*d[2]
    G=np.array(tan_gens(P,d),np.uint8); Mt,pt=echelon(pack(G,D),D); t=len(pt)
    Ps=list(set(P))
    H=[tens(a1&a2,b1&b2,c1&c2,d) for i,(a1,b1,c1) in enumerate(Ps) for (a2,b2,c2) in Ps[i+1:]]
    H=[h for h in H if h.any()]
    Mh,ph=echelon(pack(np.vstack([G]+([np.array(H,np.uint8)] if H else [])),D),D)
    E=pack(carryE(P,d)[None,:],D)[0]; inT=not reduce_vec(Mt,pt,E).any()
    print(f"[{name}] m={len(P)} D={D} codimTan={D-t} h=dim(H+Tan)/Tan={len(ph)-t} E_in_Tan={inT}",flush=True)
def randbasis(P,d,rng):
    # random invertible maps on each factor
    def rmat(n):
        while True:
            M=[rng.randrange(1,1<<n) for _ in range(n)]
            # check invertible
            B={};ok=True
            for v in M:
                for h in sorted(B,reverse=True):
                    if v>>h&1: v^=B[h]
                if v==0: ok=False;break
                B[v.bit_length()-1]=v
            if ok: return M
    Ms=[rmat(n) for n in d]
    app=lambda M,v: (lambda r: r)(sum((1<<k) for k in range(len(M)) if bin(M[k]&v).count('1')&1))
    return [(app(Ms[0],a),app(Ms[1],b),app(Ms[2],c)) for a,b,c in P]
if __name__=="__main__":
    P,d=fano(); stats(P,d,"Fano std")
    rng=random.Random(1)
    for t in range(3): stats(randbasis(P,d,rng),d,"Fano random basis")
    Q,e=dsum(P,d,P,d); stats(Q,e,"F+F")
