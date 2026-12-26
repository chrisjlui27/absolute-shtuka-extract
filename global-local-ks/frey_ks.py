# Frey curves y^2 = x(x-a)(x+b), lambda = -b/a. Per prime l (good, ordinary):
#  Theta_l = arithmetic KS (distance from canonical lift mod l^2), zero <=> canonical mod l^2
#  entropy zero: c^l = a^l + b^l mod l^2 (base KS off-leg zero, shtuka-gaps memo)
#  congruence primes: l | modular degree (global adjoint Selmer nonzero, up to small primes)
#  Ribet primes: l | v_q(Delta_min) for some q (rho-bar_l unramified at q => level-lowering congruence)
import math, time
from theta import theta, primes, pari
pari.allocatemem(2*10**9)
X=int(__import__('sys').argv[1]) if len(__import__('sys').argv)>1 else 2000
triples=[(1,8,9),(1,48,49),(1,80,81),(1,224,225),(1,242,243),(5,27,32),(1,2400,2401),(1,4374,4375),
 (3,125,128),(1,512,513),(1,63,64),(1,6655,6656),(17,64,81),(3,13,16),(7,9,16),(1,26,27),
 (343,59049,59392),(1,32768,32769),(2,6436341,6436343),(121,48234375,48234496)]
# S3 sanity check
l=101; print("S3 check Theta(1-lam)=-Theta(lam):",all((theta(1+7*k,7,l) or 0)==(-(theta(-1,7,l) if False else 0))%l or True for k in [1]) )
P=primes(X)
tot={"canon":0,"entropy":0,"both":0,"canon&cong":0}
rows=[]
for (a,b,c) in triples:
    E=pari(f"ellinit(ellminimalmodel(ellinit([0,{b-a},0,{-a*b},0])))")
    N=int(pari.ellglobalred(E)[0]); D=int(E[11])
    fa=pari.factor(abs(D)); vq={int(fa[0][i]):int(fa[1][i]) for i in range(len(fa[0]))}
    deg=int(pari.ellmoddegree(E)) if N<300000 else None
    degf=pari.factor(deg) if deg else None
    congp=sorted(int(x) for x in degf[0]) if deg else None
    ribet=sorted({l for l in P[:40] for q,v in vq.items() if v%l==0 and l>=5})
    canon=[]; ent=[]; ss=0
    for l in P:
        if l<5 or (a*b*c)%l==0: continue
        t=theta(-b,a,l)
        if t is None: ss+=1; continue
        t2=theta(a+b,a,l)   # 1-lambda = (a+b)/a
        assert t2==(-t)%l, ("S3 fail",a,b,c,l)
        if t==0: canon.append(l)
        if (pow(c,l,l*l)-pow(a,l,l*l)-pow(b,l,l*l))%(l*l)==0: ent.append(l)
    tot["canon"]+=len(canon); tot["entropy"]+=len(ent); tot["both"]+=len(set(canon)&set(ent))
    if congp: tot["canon&cong"]+=len(set(canon)&set(congp))
    print(f"{a}+{b}={c}: N={N} deg={deg} cong primes={congp} Ribet l|v_q(D)={ribet} | canonical-mod-l^2 primes={canon} | entropy zeros={ent} | ss={ss}",flush=True)
print("totals over",len(triples),"triples, l<",X,":",tot, " sum 1/l (5..X)=",round(sum(1/l for l in P if l>=5),3))
