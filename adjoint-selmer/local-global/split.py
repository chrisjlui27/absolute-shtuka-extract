# split log deg phi into: small primes {2,3} | local part prod_{ell>=5} ell^{sum_q ord_ell v_q(Delta)} (mult q) | remaining "new-congruence" part
import cypari2, math
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
T=[(1,4374),(343,59049),(2,3**10*109),(121,3**2*5**6*7**3),(1,32768),(1,242),(1,2400),(1,512),(1,4096),(1,63),(1,80),(5,27),(1,48),(3,125),(1,6560),(1,15624),(32,3093)]
print("a+b | log c | log N | log deg | log(2,3-part) | log(local Tamagawa part, ell>=5) | log(new part) | new part factored")
for a,b in T:
    E=pari.ellminimalmodel(pari.ellinit([0,b-a,0,-a*b,0])); N=int(pari.ellglobalred(E)[0]); D=E[11]
    if N>300000: continue
    deg=int(pari.ellmoddegree(E)); fa=pari.factor(N); loc=1
    for i in range(len(fa[0])):
        q=int(fa[0][i]); v=int(pari.valuation(D,q))
        if int(pari.elllocalred(E,q)[0])==1 and v>1:
            for ell,e in pari.factor(v).mattranspose():
                if int(ell)>=5: loc*=int(ell)**int(e)
    small=2**int(pari.valuation(deg,2))*3**int(pari.valuation(deg,3))
    rest=deg//small; g=math.gcd(rest,loc); new=rest//g
    print(f"{a}+{b} | {math.log(a+b):.2f} | {math.log(N):.2f} | {math.log(deg):.2f} | {math.log(small):.2f} | {math.log(g):.2f} | {math.log(new):.2f} | {pari.factor(new) if new>1 else 1}")
