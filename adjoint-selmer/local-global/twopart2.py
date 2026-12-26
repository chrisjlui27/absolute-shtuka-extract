# compare v2(deg phi) with v2(prod_q c_q) (2-part of the local Tamagawa product) and omega(N)
import cypari2, math, statistics
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
from math import gcd
rows=[]
for c in list(range(200,1200,37))+[4375,59392,6436343,48234496,32769,2401,513,4097,6561,15625,3125]:
    for a in (1,2,3,5,7,11):
        b=c-a
        if gcd(a,c)!=1 or b<=a: continue
        E=pari.ellminimalmodel(pari.ellinit([0,b-a,0,-a*b,0])); gr=pari.ellglobalred(E); N=int(gr[0])
        if N>300000: continue
        deg=int(pari.ellmoddegree(E)); w=len(pari.factor(N)[0]); tam=int(gr[2])
        rows.append((a,b,N,w,int(pari.valuation(deg,2)),int(pari.valuation(tam,2)),int(pari.valuation(deg,3)),int(pari.valuation(tam,3))))
print("a b N omega v2(deg) v2(Tam) v3(deg) v3(Tam)")
for r in rows: print(*r)
d=[r[4]-r[5] for r in rows]; print("v2(deg)-v2(Tam): mean",statistics.mean(d),"min",min(d),"max",max(d))
print("count v3(Tam)<=v3(deg):", sum(r[7]<=r[6] for r in rows), "/", len(rows))
