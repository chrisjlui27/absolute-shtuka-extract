# For trilinear Phi on A x B x C over F2 with dim B=3: test whether Hamming relations (Y_b in K_b) are spanned by line relations.
import random, itertools, sys
def bits(x,n): return [(x>>i)&1 for i in range(n)]
def Phi_eval(P,a,b,c,na,nb,nc):  # P[i][j][k]
    s=0
    for i in range(na):
        if a>>i&1:
            for j in range(nb):
                if b>>j&1:
                    for k in range(nc):
                        if c>>k&1: s+=P[i][j][k]
    return s
def singular(P,a,b,c,na,nb,nc):
    for i in range(na):
        if Phi_eval(P,1<<i,b,c,na,nb,nc)&1: return False
    for j in range(nb):
        if Phi_eval(P,a,1<<j,c,na,nb,nc)&1: return False
    for k in range(nc):
        if Phi_eval(P,a,b,1<<k,na,nb,nc)&1: return False
    return True
def rank(vecs):
    piv={}
    for g in vecs:
        for p in sorted(piv,reverse=True):
            if g>>p&1: g^=piv[p]
        if g: piv[g.bit_length()-1]=g
    return len(piv), piv
def span_basis(vecs): return list(rank(vecs)[1].values())
def intersect(U,W,N):
    # basis of span(U) ∩ span(W) via kernel of [U;W]
    U=span_basis(U); W=span_basis(W)
    rows=[(u,1<<i) for i,u in enumerate(U)]+[(w,1<<(len(U)+i)) for i,w in enumerate(W)]
    piv={}; out=[]
    for v,t in rows:
        for p in sorted(piv,reverse=True):
            if v>>p&1: v^=piv[p][0]; t^=piv[p][1]
        if v: piv[v.bit_length()-1]=(v,t)
        else:
            x=0
            for i in range(len(U)):
                if t>>i&1: x^=U[i]
            out.append(x)
    return span_basis(out)
def test(P,na,nb,nc):
    N=na*nc
    K={b:[] for b in range(1,1<<nb)}
    for a in range(1,1<<na):
        for c in range(1,1<<nc):
            ac=0
            for i in range(na):
                if a>>i&1: ac|=c<<(i*nc)
            for b in range(1,1<<nb):
                if singular(P,a,b,c,na,nb,nc): K[b].append(ac)
    Kb={b:span_basis(v) for b,v in K.items()}
    # relations: vectors in ⊕_b K_b (coords) mapping to sum b⊗Y_b = 0. Represent element of ⊕K_b as big int: block b at offset (b-1)*N
    # image in B⊗A⊗C: b⊗Y -> for each j in b: block j offset j*N
    gens=[]
    for b,basis in Kb.items():
        for y in basis:
            src=y<<((b-1)*N); img=0
            for j in range(nb):
                if b>>j&1: img|=y<<(j*N)
            gens.append((img,src))
    piv={}; rel=[]
    for img,src in gens:
        for p in sorted(piv,reverse=True):
            if img>>p&1: img^=piv[p][0]; src^=piv[p][1]
        if img: piv[img.bit_length()-1]=(img,src)
        else: rel.append(src)
    relrank=rank(rel)[0]
    # line relations
    lines=set()
    for b1 in range(1,1<<nb):
        for b2 in range(b1+1,1<<nb):
            lines.add(tuple(sorted((b1,b2,b1^b2))))
    lgens=[]
    for l in lines:
        I=Kb[l[0]]
        I=intersect(I,Kb[l[1]],N); I=intersect(I,Kb[l[2]],N)
        for y in I:
            lgens.append(sum(y<<((b-1)*N) for b in l))
    # also relations supported in a 2-dim subspace (planes) -- for nb=3 lines are the 2-dim subspaces
    lrank=rank(lgens+[])[0]
    both=rank(lgens+rel)[0]
    return relrank, lrank, both
if __name__=='__main__':
  random.seed(int(sys.argv[1]))
  bad=0;nontriv=0;T=int(sys.argv[2])
  for t in range(T):
      na,nc=random.choice([(2,3),(3,3),(3,4),(4,4)]); nb=3
      if random.random()<.5:
          P=[[[1 if random.random()<random.choice([.3,.5]) else 0 for k in range(nc)] for j in range(nb)] for i in range(na)]
      else:
          P=[[[0]*nc for j in range(nb)] for i in range(na)]
          for _ in range(random.randint(1,4)):
              a,b,c=random.randrange(1,1<<na),random.randrange(1,1<<nb),random.randrange(1,1<<nc)
              for i in range(na):
                  for j in range(nb):
                      for k in range(nc):
                          P[i][j][k]^=(a>>i&1)&(b>>j&1)&(c>>k&1)
      rr,lr,bo=test(P,na,nb,nc)
      assert bo==rr  # line relations are relations
      if rr>0: nontriv+=1
      if lr<rr:
          bad+=1
          if bad<=3: print("NOT LINE-GENERATED", na,nb,nc, P, rr, lr)
  print("tests",T,"nontrivial",nontriv,"not line-generated",bad)
