# How much of log deg(phi) do the legs explain? Kim-Ota: ord_l eta(N) = ord_l eta(N+,N-) + sum_q t(q), t(q) = v_l(v_q(Delta)).
# Leg share = sum over q||N, l>=5 with rho-bar_l irreducible of t(q) log l  vs  log deg.
import cypari2, math, time; pari=cypari2.Pari(); pari.allocatemem(2*10**9)
from frey_triples import triples
extra=[]
for base in [2,3,5,7]:
    for k in range(5,40):
        c=base**k
        if c>3*10**5: break
        for a in (1,):
            b=c-a; extra.append((a,b,c))
T=[t for t in triples if t[2]<10**7]+extra
hit=miss=0; out=[]
for (a,b,c) in T:
    t0=time.time()
    E=pari(f"ellinit(ellminimalmodel(ellinit([0,{b-a},0,{-a*b},0])))")
    N=int(pari.ellglobalred(E)[0])
    if N>250000: continue
    fN=pari.factor(N); Nq={int(fN[0][i]):int(fN[1][i]) for i in range(len(fN[0]))}
    fD=pari.factor(E[11]); vq={int(fD[0][i]):int(fD[1][i]) for i in range(len(fD[0]))}
    deg=int(pari.ellmoddegree(E)); fd=pari.factor(deg); dp={int(fd[0][i]):int(fd[1][i]) for i in range(len(fd[0]))}
    share=0.0; pred={}
    for q,e in Nq.items():
        if e!=1: continue
        v=vq[q]
        for l in [int(x) for x in pari.primes([5,max(5,v)])]:
            t=0; w=v
            while w%l==0: w//=l; t+=1
            if t and int(pari(f"#ellisomat(ellinit({E[:5]}),{l},1)[1]"))==1:
                pred[l]=pred.get(l,0)+t
    for l,t in pred.items():
        if dp.get(l,0)>=t: hit+=1
        else: miss+=1
        share+=t*math.log(l)
    out.append((a,b,c,N,deg,pred,{l:dp.get(l,0) for l in pred},share/math.log(deg) if deg>1 else 0))
    print(f"{a}+{b}={c} N={N} log deg/log N={math.log(deg)/math.log(N):.2f} predicted l-parts {pred} actual {out[-1][6]} leg share of log deg={out[-1][7]:.3f}",flush=True)
print("Kim-Ota lower bound v_l(deg) >= sum t(q): holds",hit,"fails",miss)
print("max leg share",max(o[7] for o in out),"mean",sum(o[7] for o in out)/len(out))
