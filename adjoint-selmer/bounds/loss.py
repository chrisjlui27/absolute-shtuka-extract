# Compare actual log deg(phi) with the "resultant" charge used by Murty-Pasten / Pasten
# (every other Hecke system g is charged log|Norm(a_l(f)-a_l(g))|).
import cypari2, math, sys, time
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
triples = [(1,8,9),(1,48,49),(1,63,64),(5,27,32),(1,80,81),(1,26,27),(3,125,128),(1,242,243),(1,224,225),(27,512,539),(1,2400,2401),(1,4374,4375),(2,6561,6563)]
Nmax = int(sys.argv[1]) if len(sys.argv)>1 else 4000
print("a+b=c | N | r(systems) | l | mu | log deg | resultant charge log R_l | Y-charge (mu-1)log N | ratio charge/logdeg | (2+eps)logN target")
for a,b,c in triples:
    E = pari.ellinit([0,b-a,0,-a*b,0]); E = pari.ellminimalmodel(E)
    N = int(pari.ellglobalred(E)[0])
    if N > Nmax: print(a,b,c,"N=",N,"skipped"); continue
    t=time.time()
    deg = int(pari.ellmoddegree(E))
    l = 2
    while N % l == 0: l = int(pari.nextprime(l+1))
    alpha = int(pari.ellap(E,l))
    x = pari('x'); P = pari(1); r = 0
    for d in pari.divisors(N):
        mf = pari.mfinit([d,2],0)
        if int(pari.mfdim(mf))==0: continue
        M = pari.mfheckemat(mf, l)
        P = P*pari.charpoly(M); r += int(pari.mfdim(mf))
    mu = 0; Q = P
    while pari.subst(Q,'x',alpha)==0:
        Q = Q/(x-alpha); mu += 1
    logR = math.log(abs(int(pari.subst(Q,'x',alpha))))
    ld = math.log(deg); lN = math.log(N)
    print(f"{a}+{b}={c} | {N} | {r} | {l} | {mu} | {ld:.2f} | {logR:.1f} | {(mu-1)*lN:.1f} | {(logR+(mu-1)*lN)/ld:.1f} | {2*lN:.2f}   [{time.time()-t:.0f}s]", flush=True)
