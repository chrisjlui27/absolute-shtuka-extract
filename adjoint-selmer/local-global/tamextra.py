import cypari2
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
for a,b in [(2,3**10*109),(343,59049),(121,3**2*5**6*7**3),(1,4374),(1,32768),(1,2400)]:
    E=pari.ellminimalmodel(pari.ellinit([0,b-a,0,-a*b,0])); N=int(pari.ellglobalred(E)[0]); D=E[11]
    fa=pari.factor(N); need={}; info=[]
    for i in range(len(fa[0])):
        q=int(fa[0][i]); v=int(pari.valuation(D,q)); mult=int(pari.elllocalred(E,q)[0])==1
        info.append((q,v,'mult' if mult else 'add'))
        if mult and v>1:
            for ell,e in pari.factor(v).mattranspose():
                if int(ell)>=5: need[int(ell)]=need.get(int(ell),0)+int(e)
    deg=int(pari.ellmoddegree(E))
    print(f"{a}+{b}: N={N} deg={pari.factor(deg)} primes={info} need={need} got={ {l:int(pari.valuation(deg,l)) for l in need} }")
