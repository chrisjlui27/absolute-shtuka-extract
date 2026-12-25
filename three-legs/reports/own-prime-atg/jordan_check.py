from jordan import jordan_type, vp
import math
ok=0; tot=0
for p in [2,3,5,7]:
    for N in range(1,19):
        q=p**vp(N,p); m=N//q
        lam,_=jordan_type(N,p); lm,_=jordan_type(m,p)
        pred=sorted([q*x for x in lm]*q,reverse=True)
        g=0
        for x in lam: g=math.gcd(g,x)
        c=(lam==pred) and (p**vp(g,p)==q) and len(lam)==N
        tot+=1; ok+=c
        if not c: print("FAIL",p,N)
print(f"inflation (b) + gcd datum (c) + #blocks=N: {ok}/{tot}")
