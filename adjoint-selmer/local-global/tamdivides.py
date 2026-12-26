# Test the predicted local piece of deg phi: for ell>=5, ell^{sum_q ord_ell v_q(Delta)} | deg phi_E
# (Wiles Sigma-Selmer = eta = deg (ARS, ell^2 not | N) contains the Tamagawa/level-lowering part).
import cypari2, math, time
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
from math import gcd
tested=0; oks=[]; fails=[]; hits=0; t0=time.time()
extra=[(1,242),(1,4374),(2,3**10*109),(343,59049),(1,2400),(1,6560),(1,15624),(32,3093)]
pairs=[(a,c-a) for c in range(3,301) for a in range(1,c//2+1) if gcd(a,c)==1]+extra
for a,b in pairs:
    if time.time()-t0>300: break
    E=pari.ellminimalmodel(pari.ellinit([0,b-a,0,-a*b,0])); N=int(pari.ellglobalred(E)[0])
    if N>250000: continue
    D=E[11]; fa=pari.factor(N); need={}
    for i in range(len(fa[0])):
        q=int(fa[0][i]); v=int(pari.valuation(D,q))
        if int(pari.elllocalred(E,q)[0])!=1: continue  # multiplicative primes only (Tate curve)
        for ell,e in pari.factor(v).mattranspose() if v>1 else []:
            ell=int(ell); e=int(e)
            if ell>=5: need[ell]=need.get(ell,0)+e
    if not need: continue
    deg=int(pari.ellmoddegree(E)); tested+=1
    for ell,e in need.items():
        got=int(pari.valuation(deg,ell))
        flag = "ell|N" if N%ell==0 else ""
        if got<e: fails.append((a,b,N,ell,e,got,flag))
        else: hits+=1; oks.append((a,b,N,ell,e,got,flag))
        if got>e: pass
print("multiplicative q only");print(f"curves with some ell>=5 dividing some v_q(Delta): {tested}; (curve,ell) pairs satisfied: {hits}; failures: {len(fails)}")
for f in fails[:40]: print("  FAIL a,b,N,ell,needed,ord_ell deg,note:", f)

for o in oks[:15]: print("  OK", o)
print("ok pairs with ell|N:", sum(1 for o in oks if o[6]), " fails with ell|N:", sum(1 for f in fails if f[6]))
