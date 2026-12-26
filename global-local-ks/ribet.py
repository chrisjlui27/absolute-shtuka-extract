# Leg data -> global Selmer: for q || N with l | v_q(Delta_min), rho-bar_l is unramified at q (Tate curve),
# so (Ribet) f is congruent mod l to a form of level N/q, hence l | congruence number, = l | deg(phi) when l^2 does not divide N (ARS).
import cypari2; pari=cypari2.Pari(); pari.allocatemem(2*10**9)
from frey_triples import triples
for (a,b,c) in triples:
    E=pari(f"ellinit(ellminimalmodel(ellinit([0,{b-a},0,{-a*b},0])))")
    N=int(pari.ellglobalred(E)[0]); fN=pari.factor(N); Nq={int(fN[0][i]):int(fN[1][i]) for i in range(len(fN[0]))}
    fD=pari.factor(E[11]); vq={int(fD[0][i]):int(fD[1][i]) for i in range(len(fD[0]))}
    deg=int(pari.ellmoddegree(E)); fd=pari.factor(deg); dp={int(fd[0][i]):int(fd[1][i]) for i in range(len(fd[0]))}
    rows=[]
    for q,e in Nq.items():
        if e!=1: continue
        for l in [int(x) for x in pari.primes([5,max(5,vq[q])])]:
            if vq[q]%l==0:
                irr = int(pari(f"#ellisomat(ellinit({E[:5]}),{l},1)[1]"))==1
                rows.append((q,vq[q],l,irr,dp.get(l,0)))
    print(f"{a}+{b}={c}: N={N} deg={deg}={dict(dp)} | (q, v_q(D), l, rho-bar_l irreducible, v_l(deg)) {rows}")
