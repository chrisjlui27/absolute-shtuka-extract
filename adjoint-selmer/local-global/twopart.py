# how big is the ell in {2,3} part of deg phi on Frey curves, vs omega(N) and log c
import cypari2, math
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
from math import gcd
rows=[]
for c in list(range(200,1200,37))+[4375,59392,6436343,48234496,32769,2401,513,4097,6561,15625,3125]:
    for a in (1,2,3,5,7,11):
        b=c-a
        if gcd(a,c)!=1 or b<=a: continue
        E=pari.ellminimalmodel(pari.ellinit([0,b-a,0,-a*b,0])); N=int(pari.ellglobalred(E)[0])
        if N>300000: continue
        deg=int(pari.ellmoddegree(E)); w=len(pari.factor(N)[0])
        v2=int(pari.valuation(deg,2)); v3=int(pari.valuation(deg,3))
        rows.append((a,b,c,N,w,v2,v3,math.log(deg),math.log(c)))
print("a b c N omega(N) v2(deg) v3(deg) logdeg logc  (v2*log2)/logdeg")
for r in rows: print(*r[:7], f"{r[7]:.2f} {r[8]:.2f} {r[5]*math.log(2)/r[7]:.2f}")
import statistics
print("mean share of log deg in 2-part:", statistics.mean(r[5]*math.log(2)/r[7] for r in rows if r[7]>0))
print("mean v2(deg)-omega(N):", statistics.mean(r[5]-r[4] for r in rows), " min:", min(r[5]-r[4] for r in rows))
