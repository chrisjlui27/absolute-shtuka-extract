# Check: Dwork correction g=P/H splits the base log-KS cocycle C_p at the leg 1:
# P + C_p*H divisible by (lambda-1)^p in F_p[lambda]  (log condition at leg 1)
import json
from math import comb
def polymod(a,p):
    a=[x%p for x in a]
    while a and a[-1]==0: a.pop()
    return a
def mulp(a,b,p):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%p
    return r
def addp(a,b,p):
    n=max(len(a),len(b)); return [((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p for i in range(n)]
def val_at_1(a,p):
    a=polymod(a,p); v=0
    while a:
        n=len(a)-1; q=[0]*n; r=a[n]
        for i in range(n-1,-1,-1):
            q[i]=r; r=(a[i]+r)%p
        if r!=0: return v
        a=polymod(q,p); v+=1
    return 10**9
for p in [3,5,7,11,13]:
    d=json.load(open(f"dwork_g_p{p}.json"))
    P,H=d["P"],d["H"]
    C=[0]*(p+1)
    for r in range(1,p): C[r]=(comb(p,r)*(-1)**r)//p
    S=addp(P,mulp(C,H,p),p)
    print(f"p={p}: deg P={len(P)-1}, ord0(P)={next(i for i,x in enumerate(P) if x)}, degP-degH={len(P)-len(H)}, ord_1(P+C_p*H)={val_at_1(S,p)} (log at leg 1 needs >= p)")
