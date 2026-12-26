# Pass numerics, script 5: for (Frey curve, l) find which newforms g of level M | N satisfy
# l | Norm(a_p(g) - a_p(f)) for all primes p <= B, p not dividing N*l  (necessary condition for f ≡ g mod some λ | l).
import sys, json, time
exec(open('/tmp/num/s1_deg.py').read().split('if __name__')[0])
a,b,l=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); B=int(sys.argv[4]) if len(sys.argv)>4 else 150
E,N,d=frey_best(a,b); ap=pari.ellan(E,B)
hits=[]
for M in [int(x) for x in pari.divisors(N)]:
    if M<11: continue
    mf=pari.mfinit([M,2],0)
    if int(pari.mfdim(mf))==0: continue
    vF=pari.mfeigenbasis(mf)
    for F in vF:
        co=pari.mfcoefs(F,B)
        ok=True; ps=[]
        for p in [int(x) for x in pari.primes(pari.primepi(B))]:
            if N%p==0 or p==l: continue
            nm=pari.norm(co[p]-int(ap[p-1]))
            if int(nm)%l!=0: ok=False; break
        if ok:
            same = (M==N and all(str(pari.type(co[p]))!='t_POLMOD' and int(co[p])==int(ap[p-1]) for p in [2,3,5,7,11,13,17,19,23] if N%p))
            dK = int(pari.poldegree(co[1].mod())) if str(pari.type(co[1]))=='t_POLMOD' else 1
            if not same: hits.append(dict(M=M,dK=dK))
print(json.dumps(dict(a=a,b=b,N=N,l=l,hits=hits)),flush=True)
