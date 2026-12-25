# H2: subspace V of F2 n x m matrices spanned by rank-ones. Exists free Z/4 lift containing a rank-one lift of every rank-one in V?
# Unknowns tau_k in Mat (bitmask nm) for a basis of rank-ones e_k. Condition for rank-one x = sum_{k in I} e_k:
#   sum_I tau_k + e2(I) in Tan_x + V.
import random, sys, itertools
def outer(b,c,n,m):  # b,c bitmasks
    x=0
    for i in range(n):
        if b>>i&1: x|=c<<(i*m)
    return x
class Basis:
    def __init__(s): s.p={}  # pivot->vec
    def reduce(s,v):
        for p in sorted(s.p,reverse=True):
            if v>>p&1: v^=s.p[p]
        return v
    def add(s,v):
        v=s.reduce(v)
        if v:
            s.p[v.bit_length()-1]=v; return True
        return False
def coords(v, basisvecs):  # express v in terms of independent list via elimination with tracking
    # gaussian with tracking
    rows=[(b,1<<k) for k,b in enumerate(basisvecs)]
    piv={}
    for vec,tr in rows:
        for p in sorted(piv,reverse=True):
            if vec>>p&1: vec^=piv[p][0]; tr^=piv[p][1]
        if vec: piv[vec.bit_length()-1]=(vec,tr)
    tr=0
    for p in sorted(piv,reverse=True):
        if v>>p&1: v^=piv[p][0]; tr^=piv[p][1]
    assert v==0
    return tr
def perp_basis(gens,N):
    # basis of annihilator of span(gens) in F2^N: compute rref of gens, then nullspace
    piv={}
    for g in gens:
        for p in sorted(piv,reverse=True):
            if g>>p&1: g^=piv[p]
        if g:
            p=g.bit_length()-1
            for q in list(piv):
                if piv[q]>>p&1: piv[q]^=g
            piv[p]=g
    free=[i for i in range(N) if i not in piv]
    out=[]
    for f in free:
        psi=1<<f
        for p,g in piv.items():
            if g>>f&1: psi|=1<<p
        out.append(psi)
    return out
def test(n,m,gens_rank1):
    N=n*m
    Vb=Basis(); basis=[]; 
    for (b,c) in gens_rank1:
        x=outer(b,c,n,m)
        if Vb.add(x): basis.append(x)
    d=len(basis)
    Vvecs=basis
    ones=[]
    for b in range(1,1<<n):
        for c in range(1,1<<m):
            x=outer(b,c,n,m)
            if Vb.reduce(x)==0: ones.append((b,c,x))
    rows=[]
    for b,c,x in ones:
        I=coords(x,basis)
        idx=[k for k in range(d) if I>>k&1]
        e2=0
        for k,l in itertools.combinations(idx,2): e2^=basis[k]&basis[l]
        tan=[outer(1<<i,c,n,m) for i in range(n)]+[outer(b,1<<j,n,m) for j in range(m)]
        for psi in perp_basis(tan+Vvecs,N):
            row=0
            for k in idx: row|= psi<<(k*N)
            rows.append((row, bin(psi&e2).count('1')&1))
    # solve
    piv={}
    for row,rhs in rows:
        for p in sorted(piv,reverse=True):
            if row>>p&1: row^=piv[p][0]; rhs^=piv[p][1]
        if row==0:
            if rhs: return False,d,len(ones)
            continue
        piv[row.bit_length()-1]=(row,rhs)
    return True,d,len(ones)
if __name__=="__main__":
    seed=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(seed)
    fails=0; st=[]
    for t in range(T):
        n,m=random.choice([(3,3),(3,4),(4,4),(4,5),(5,5),(5,6),(6,6)])
        k=random.randint(3, n+m+3)
        gens=[(random.randrange(1,1<<n),random.randrange(1,1<<m)) for _ in range(k)]
        ok,d,no=test(n,m,gens)
        st.append(no-d)
        if not ok:
            fails+=1; print("FAIL",n,m,gens,flush=True)
    print("tests",T,"fails",fails,"avg extra rank-ones",sum(st)/len(st))
