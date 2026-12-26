# Check: for Frey curve E and q | N with ell | v_q(Delta), ell>=5, a newform g of level N/q
# is congruent to E mod lambda | ell; report ord_lambda((q+1)^2 - a_q(g)^2) vs ord_ell v_q(Delta).
import cypari2
pari = cypari2.Pari(); pari.allocatemem(3*10**9)
pari(r'''
lowcheck(a,b,q,ell,B)=
{
  my(E=ellminimalmodel(ellinit([0,b-a,0,-a*b,0])), N=ellglobalred(E)[1], M=N/q, mf, L, res=List());
  mf=mfinit([M,2],0); L=mfeigenbasis(mf);
  for(i=1,#L,
    my(f=L[i], P=mffields(mf)[i], co=mfcoefs(f,B), nf, pr, ok, bestv);
    if(poldegree(P)==1, P=y-1);  \\ rational: use trivial field
    nf=nfinit(P); pr=idealprimedec(nf,ell);
    for(j=1,#pr,
      ok=1;
      forprime(p=2,B, if(N%p==0||p==ell, next);
        my(x=liftall(co[p+1])-ellap(E,p));
        if(x!=0 && nfeltval(nf,x,pr[j])<1, ok=0; break));
      if(ok,
        my(aq=liftall(co[q+1]), t=(q+1)^2-aq^2, s1=(q+1)-aq, s2=(q+1)+aq);
        listput(res,[M,i,poldegree(P),pr[j].e,
          if(t==0,"inf",nfeltval(nf,t,pr[j])),
          if(s1==0,"inf",nfeltval(nf,s1,pr[j])), if(s2==0,"inf",nfeltval(nf,s2,pr[j]))]))));
  [N, valuation(E.disc,q), Vec(res)];
}''')
for (a,b,q,ell) in [(1,242,3,5),(1,4374,3,7)]:
    r = pari(f'lowcheck({a},{b},{q},{ell},300)')
    print(f"{a}+{b}: N={r[0]}, q={q}, v_q(Delta)={r[1]}, ell={ell}")
    print("   congruent newforms at level N/q: [M, index, [K:Q], e(lambda), ord((q+1)^2-a_q^2), ord(q+1-a_q), ord(q+1+a_q)] =", r[2])
