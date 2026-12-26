# Pass numerics, script 1: modular degree of Frey curves, factored and split by prime type.
import cypari2, time, math, sys, json, random
from math import gcd, log
pari = cypari2.Pari(); pari.allocatemem(2*10**9); pari.default("parisizemax", 4*10**9)
def rad(n):
    return int(pari(f"factorback(factor({n})[,1])")) if n>1 else 1
def frey_best(a,b):
    """Twists of y^2=x(x-a)(x+b) by d in {1,-1,2,-2}; return min-conductor minimal model."""
    best=None
    for d in (1,-1,2,-2):
        E=pari(f"ellminimalmodel(ellinit([0,{d}*({b}-{a}),0,-{d*d}*{a}*{b},0]))")
        N=int(pari.ellglobalred(E)[0])
        if best is None or N<best[1]: best=(E,N,d)
    return best
def moddeg_class(E, tmax):
    """deg for E and min over isogeny class (= optimal curve, assuming Manin const 1)."""
    t=time.time(); dE=pari.ellmoddegree(E); dE=int(dE) if dE.type()=='t_INT' else float(dE); tE=time.time()-t
    if tE>tmax: return dE,None,tE
    L=pari.ellisomat(E,0,1)
    curves=L[0]; dmin=dE if isinstance(dE,int) else 10**100
    for c in curves:
        Ec=pari.ellminimalmodel(pari.ellinit([c[0],c[1]]))
        v=pari.ellmoddegree(Ec)
        if v.type()=='t_INT': dmin=min(dmin,int(v))
    return dE,dmin,time.time()-t
def analyse(a,b,tmax=25):
    c=a+b; E,N,d=frey_best(a,b)
    t=time.time()
    dE,dopt,tt=moddeg_class(E,tmax)
    deg = dopt if dopt is not None else dE
    Dmin=int(pari.member_disc(E)) if hasattr(pari,'member_disc') else int(E[11])
    Nf=dict((int(p),int(e)) for p,e in zip(*[list(x) for x in pari.factor(N)]))
    Df=dict((int(p),int(e)) for p,e in zip(*[list(x) for x in pari.factor(abs(Dmin))]))
    gf=dict((int(p),int(e)) for p,e in zip(*[list(x) for x in pari.factor(deg)]))
    q=log(c)/log(rad(a*b*c))
    rec=dict(a=a,b=b,c=c,twist=d,N=N,Nfac=Nf,vDelta=Df,degE=dE,degopt=dopt,deg=deg,degfac=gf,q=q,time=round(tt,2))
    return rec
if __name__=="__main__":
    triples=json.load(open(sys.argv[1])); out=sys.argv[2]
    res=[]
    for a,b in triples:
        try:
            r=analyse(a,b)
        except Exception as e:
            print("fail",a,b,e,flush=True); continue
        res.append(r); print(json.dumps(r),flush=True)
    json.dump(res,open(out,"w"))
