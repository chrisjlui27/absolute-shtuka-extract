# Pass numerics, script 2: congruence number r_E (Agashe-Ribet-Stein) of the newform f_E in S_2(Gamma0(N), Z)
# (full cuspidal space, oldforms included). L = forms with integral q-expansion (Sturm bound), V' = Hecke complement of f.
# r_E = [L : Z f + (L cap V')] = |det(f | Z-basis of L cap V')| in an L-basis.
import cypari2, sys, json, time
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
def congnum(Ecoeffs, verbose=False):
    T0=time.time()
    E=pari.ellinit(Ecoeffs); N=int(pari.ellglobalred(E)[0])
    mf=pari.mfinit([N,2],1); d=int(pari.mfdim(mf))
    if d==1: return N,1,1
    F=pari.mffromell(E)[1]
    fc=pari.mftobasis(mf,F)
    idx=int(pari(f"{N}*prod(i=1,#factor({N})[,1],1+1/factor({N})[i,1])"))
    n=idx//6+10
    X=pari.mfcoefs(mf,n); X=pari(f"({X})[2..{n+1},]")
    Lq=pari.matrixqz(X,-2)
    Lc=pari.matinverseimage(X,Lq)        # columns: L-basis in mfbasis coords
    Li=pari.matsolve(Lc,pari.matid(d))
    fL=Li*pari.Col(fc)                   # f in L-coords (integral, primitive)
    aps=pari.ellan(E,400)
    blocks=[]; rank=0; p=2
    while rank<d-1 and p<400:
        if N%p:
            T=Li*pari.mfheckemat(mf,p)*Lc - int(aps[p-1])*pari.matid(d)
            blocks.append(T)
            rank=int(pari.matrank(pari.matconcat(blocks)))
        p=int(pari.nextprime(p+1))
    assert rank==d-1,(rank,d)
    W=pari.matrixqz(pari.matimage(pari.matconcat(blocks)),-2)  # Z-basis of L cap V'
    r=abs(int(pari.matdet(pari.matconcat([fL,W]))))
    if verbose: print('t',time.time()-T0)
    return N,d,r
