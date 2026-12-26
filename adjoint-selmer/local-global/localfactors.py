# local-global pass: local Tamagawa factors vs global size on Frey curves
import cypari2, math
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
triples = [(1,8),(1,4374),(343,59049),(2,3**10*109),(11**2,3**2*5**6*7**3),(1,2**15),(1,26),
           (1,242),(1,80),(3,125),(1,63),(1,2400),(1,512),(5,27),(1,4096),(1,48)]
def frey(a,b):
    E = pari.ellinit([0, b-a, 0, -a*b, 0])   # y^2 = x(x-a)(x+b)
    return pari.ellminimalmodel(E)
print("a+b=c | N | logc | logN | logdeg | sum_q log v_q(Delta) | log prod Tam_q | log d(abc) | (logdeg-logN)/logc")
for a,b in triples:
    c=a+b; E=frey(a,b); gr=pari.ellglobalred(E); N=int(gr[0])
    D=int(E[11]); fa=pari.factor(N)
    sv=0.0; st=0.0; rows=[]
    for i in range(len(fa[0])):
        q=int(fa[0][i]); vd=int(pari.valuation(D,q)); loc=pari.elllocalred(E,q); cq=int(loc[3])
        rows.append((q,vd,int(loc[0]),cq)); sv+=math.log(max(vd,1)); st+=math.log(cq)
    deg=int(pari.ellmoddegree(E)) if N<300000 else None
    ld=math.log(deg) if deg else float('nan')
    dab=int(pari.numdiv(a*b*c))
    print(f"{a}+{b}={c} | {N} | {math.log(c):.2f} | {math.log(N):.2f} | {ld:.2f} | {sv:.2f} | {st:.2f} | {math.log(dab):.2f} | {(ld-math.log(N))/math.log(c):.3f}")
    print("    (q, v_q(Delta_min), f_q, c_q):", rows)
