# For each Galois orbit [g] of newforms of level d | N (g != f), compute
#   G([g]) = gcd_{p<=B, p∤N} |Norm(a_p(f) - a_p(g))|   (an upper bound for Pasten's eta_f([g]),
# sharp up to primes of the index of Z[a_p] in the Hecke order) and compare
#   sum log G  vs  log deg phi  vs  the single-prime charge log|Norm(a_l(f)-a_l(g))|.
import cypari2, math, sys
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
triples = [(1,48,49),(1,26,27),(1,242,243),(1,224,225),(1,2400,2401),(27,512,539),(1,4374,4375)]
B = 200
for a,b,c in triples:
    E = pari.ellminimalmodel(pari.ellinit([0,b-a,0,-a*b,0]))
    N = int(pari.ellglobalred(E)[0]); deg = int(pari.ellmoddegree(E))
    ps = [int(p) for p in pari.primes(pari.primepi(B)) if N % int(p)]
    l = ps[0]
    ap = {p:int(pari.ellap(E,p)) for p in ps}
    tot = 0.0; todd=0.0; charge = 0.0; nonunit = []
    for d in pari.divisors(N):
        mf = pari.mfinit([d,2],0)
        if int(pari.mfdim(mf))==0: continue
        fields = pari.mffields(mf); eig = pari.mfeigenbasis(mf)
        for F,K in zip(eig, fields):
            co = pari.mfcoefs(F, B)
            degK = int(pari.poldegree(K)) if str(pari.type(K))=='t_POL' else 1
            Ky = K if str(pari.type(K))=='t_POL' else pari('y')
            def nrm(p):
                vv = pari.lift(co[p])
                r = pari.polresultant(Ky, ap[p]-vv, pari('y'))
                assert str(pari.type(r))=='t_INT', (p, K, co[p], r)
                return abs(int(r))
            g = 0; same = (degK==1)
            for p in ps:
                n = nrm(p); g = math.gcd(g, n)
                if n != 0: same = False
            if same: continue  # this is f itself (or a form with same a_p, i.e. f at level N)
            if g == 0: g = 1
            tot += math.log(g); go=g
            while go%2==0: go//=2
            todd += math.log(go); c1 = nrm(l)
            charge += math.log(c1) if c1 else math.log(N)*degK
            if g > 1: nonunit.append((d,degK,int(g)))
    print(f"{a}+{b}={c} N={N} log deg={math.log(deg):.2f} deg={pari.factor(deg)}  sum log gcd-eta={tot:.2f} (odd part {todd:.2f}, log odd deg={math.log(deg/2**int(pari.valuation(deg,2))):.2f})  single-prime charge={charge:.1f}  orbits with odd eta>1: {[x for x in nonunit if x[2]%2 or x[2]>2**int(pari.valuation(x[2],2))]}  #orbits={len(nonunit)}", flush=True)
