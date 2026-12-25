# Good-lift affine space for a bilinear map Phi: F2^n x F2^m -> F2^r.
# Phi[s][i][j] in {0,1}. Lift = 0/1 lift + 2*beta. Good iff every F2-zero (a,b) lifts to a Z/4 zero.
# Condition per zero z=(a,b): o(z)+beta(z) in T_z = span{Phi(e_i,b)} + span{Phi(a,e_j)}  (in F2^r)
import itertools, random, sys
def vecs(n): return [tuple((x>>k)&1 for k in range(n)) for x in range(1<<n)]
def phi_eval(P,a,b,mod):
    r=len(P); return [sum(P[s][i][j]*a[i]*b[j] for i in range(len(a)) for j in range(len(b)))%mod for s in range(r)]
def rref_add(basis,row):
    # basis: dict pivot->row (int bitmask with rhs as bit 'nv'); returns False if inconsistent
    for p,v in basis.items():
        if row>>p&1: row^=v
    return row
def span_perp(gens,r):
    # basis of annihilator of span(gens) in F2^r, gens as ints
    B=[]
    for g in gens:
        for b in B:
            if g & (1<<(b.bit_length()-1)) : g^=b
        if g: B.append(g); B.sort(reverse=True)
    # reduce fully
    lam=[]
    for x in range(1,1<<r):
        if all(bin(x&g).count('1')%2==0 for g in gens): lam.append(x)
    # basis of lam space
    LB=[]
    for x in lam:
        y=x
        for b in LB:
            if y & (1<<(b.bit_length()-1)): y^=b
        if y: LB.append(y); LB.sort(reverse=True)
    return LB
def conditions(P,n,m,r):
    """list of (row bitmask over beta vars, rhs). var index s*n*m+i*m+j"""
    rows=[]
    V=vecs(n); W=vecs(m)
    for a in V:
        for b in W:
            v2=phi_eval(P,a,b,4)
            if any(x%2 for x in v2): continue
            o=sum(((v2[s]//2)&1)<<s for s in range(r))
            gens=[]
            for i in range(n):
                e=[0]*n; e[i]=1; g=phi_eval(P,e,b,2); gens.append(sum(g[s]<<s for s in range(r)))
            for j in range(m):
                e=[0]*m; e[j]=1; g=phi_eval(P,a,e,2); gens.append(sum(g[s]<<s for s in range(r)))
            for lam in span_perp(gens,r):
                row=0
                for s in range(r):
                    if lam>>s&1:
                        for i in range(n):
                            if a[i]:
                                for j in range(m):
                                    if b[j]: row|=1<<(s*n*m+i*m+j)
                rhs=bin(lam&o).count('1')%2
                rows.append((row,rhs))
    return rows
def solve(rows,nv):
    piv={}  # pivot bit -> (row,rhs)
    for row,rhs in rows:
        for p in sorted(piv,reverse=True):
            if row>>p&1: r2,h2=piv[p]; row^=r2; rhs^=h2
        if row==0:
            if rhs: return None
            continue
        p=row.bit_length()-1
        # reduce others
        for q in list(piv):
            r2,h2=piv[q]
            if r2>>p&1: piv[q]=(r2^row,h2^rhs)
        piv[p]=(row,rhs)
    return piv
def randP(r,n,m,dens=0.5):
    return [[[1 if random.random()<dens else 0 for j in range(m)] for i in range(n)] for s in range(r)]
if __name__=="__main__":
    random.seed(1)
    bad=0
    for t in range(300):
        r,n,m=random.choice([(2,3,3),(3,3,3),(3,3,4),(3,4,4),(4,3,3)])
        P=randP(r,n,m,random.choice([.3,.5,.7]))
        if solve(conditions(P,n,m,r),r*n*m) is None: bad+=1; print("FAIL",P)
    print("fails",bad)
