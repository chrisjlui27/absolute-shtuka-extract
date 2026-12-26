# Duality test at a congruence prime l: does the global tangent space (Sel = tangent of T_m/l) move a_l to first order?
# T_m/l acts on the generalized eigenspace V of f's system mod l in cuspidal modular symbols (plus part) of level N.
# m = ideal of the nilpotents n_p = T_p - a_p(f); cotangent m/m^2 = dual of Sel (R=T). Test: is n_l in m^2 ?
# If not, some Selmer class changes the unit-root character at l, so localization Sel -> L_l (a line) is onto,
# and the Poitou-Tate condition at l is empty.
import sys, random
import cypari2; pari=cypari2.Pari(); pari.allocatemem(4*10**9)
def run(a,b,c,l,P=60):
    E=pari(f"ellinit(ellminimalmodel(ellinit([0,{b-a},0,{-a*b},0])))")
    N=int(pari.ellglobalred(E)[0])
    M=pari(f"msinit({N},2,1)"); S=pari.mscuspidal(M)[0]
    ps=[int(p) for p in pari.primes([2,P])]+[int(q) for q in pari.factor(N)[0] if int(q)>P]
    T={}
    for p in ps:
        Tp=pari.mshecke(M,p,S)
        den=int(pari.denominator(Tp))
        if den%l==0: print("denominator divisible by l at p",p); return
        ap=int(pari.ellak(E,p))
        T[p]=(Tp,ap)
    d=int(pari.matsize(T[2][0])[0])
    # common generalized eigenspace of the system (T_p - a_p) for all p, mod l (successive restriction)
    K=pari.Mod(pari.matid(d),l)
    for p in ps:
        k0=int(pari.matsize(K)[1])
        if k0==0: break
        Np=pari.Mod(T[p][0]-T[p][1]*pari.matid(d),l)*K
        X=pari(f"(K,B)->matinverseimage(K,B)")(K,Np)    # action on span(K)
        Z=pari.matker(X**k0)
        K=K*Z
    k=int(pari.matsize(K)[1])
    # restrict nilpotents
    nil={}
    for p in ps:
        Np=pari.Mod(T[p][0]-T[p][1]*pari.matid(d),l)*K
        X=pari.matsolve(pari.matconcat([K]) ,Np) if False else pari(f"(K,B)->matinverseimage(K,B)")(K,Np)
        nil[p]=X
    def vec(Mx): return pari.concat([Mx[i] for i in range(k)]) if False else pari(f"(X)->concat(Vec(X))")(Mx)
    # span of m (words length>=1) and m^2 (length>=2), closure by multiplication
    def span(gens):
        basis=pari.matrix(k*k,0); mats=[]
        frontier=list(gens)
        while frontier:
            new=[]
            for X in frontier:
                v=pari(f"(X)->Mod(lift(Col(concat(Vec(X)))),{l})")(X)
                cand=pari.matconcat([basis,v])
                if int(pari.matrank(cand))>int(pari.matrank(basis)) if int(pari.matsize(basis)[1])>0 else int(pari.matrank(cand))>0:
                    basis=cand; mats.append(X); new.append(X)
            frontier=[X*Y for X in new for Y in gens]
        return basis
    gens=[nil[p] for p in ps]
    m=span(gens)
    m2=span([X*Y for X in gens for Y in gens])
    rm=int(pari.matrank(m)) if int(pari.matsize(m)[1]) else 0
    rm2=int(pari.matrank(m2)) if int(pari.matsize(m2)[1]) else 0
    vl=pari(f"(X)->Mod(lift(Col(concat(Vec(X)))),{l})")(nil[l]) if l in nil else None
    inm2=None
    if vl is not None:
        inm2 = rm2>0 and int(pari.matrank(pari.matconcat([m2,vl])))==rm2 or (rm2==0 and int(pari.matrank(pari.Mat(vl)))==0)
    print("nil ranks",[int(pari.matrank(nil[p])) for p in ps[:12]],"rm",rm,"rm2",rm2)
    print(f"{a}+{b}={c} N={N} l={l} cusp dim={d} rank T_m/l={k} dim Sel=dim m/m^2={rm-rm2} | a_l(f)={int(pari.ellak(E,l))} ordinary={int(pari.ellak(E,l))%l!=0} | n_l in m^2: {inm2}",flush=True)
if __name__=="__main__":
    a,b,c,l=map(int,sys.argv[1:5]); run(a,b,c,l)
