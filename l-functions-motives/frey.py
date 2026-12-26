import cypari2, math, time
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
triples = [(1,8,9),(1,48,49),(1,80,81),(1,224,225),(1,242,243),(5,27,32),(1,2400,2401),(1,4374,4375),
 (3,125,128),(1,512,513),(2,3**10*109,23**5),(7**3,3**10,2**11*29),(11**2,3**2*5**6*7**3,2**21*23),
 (1,5**6*7,2**11*... ) if False else (13,2**8*...,0) if False else (1,63,64),(1,6655,6656),(17,64,81),(1,2**15,2**15+1),(3,13,16),(7,9,16),(1,26,27)]
def rad(n):
    return int(pari(f"factorback(factor({n})[,1])"))
print("a b c | q=log c/log rad | N | sz=log|Dmin|/log N | logdeg/logN | 2hF | L(Sym2,1)")
for (a,b,c) in triples:
    if not isinstance(b,int) or a+b!=c: continue
    if a%2==0 and b%2==0: continue
    # Frey curve y^2 = x(x-a)(x+b)
    E = pari(f"ellinit(ellminimalmodel(ellinit([0,{b-a},0,{-a*b},0])))")
    N = int(pari.ellglobalred(E)[0]); D = abs(int(E[11]))
    q = math.log(c)/math.log(rad(a*b*c))
    t=time.time()
    try:
        deg = int(pari.ellmoddegree(E))
    except Exception as e:
        deg = None
    om = pari.ellperiods(E)  # not necessarily Neron normalized; use E.area
    area = float(pari(f"ellinit({E}).area")) if False else float(pari("(E)->E.area")(E))
    hF2 = -math.log(area)   # 2 h_F up to constant, Néron differential of minimal model
    try:
        L = float(pari.lfun(pari.lfunsympow(E,2),2).real())
    except Exception as e:
        L = float('nan')
    print(a,b,c,f"| {q:.3f} | {N} | {math.log(D)/math.log(N):.3f} | {math.log(deg)/math.log(N) if deg else None:.3f} | {hF2:.3f} | {L:.3f}  ({time.time()-t:.1f}s) deg={deg}", flush=True)
