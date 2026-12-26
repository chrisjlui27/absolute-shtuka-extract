# growth of local (Tamagawa / log v_q) data vs height log c along 1 + (3^k - 1) = 3^k and 1 + (2^k-1)=2^k
import cypari2, math
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
print("family | k | log c | log N | log prod c_q | sum_q log v_q(Delta) | ratio (log prod c_q)/log c")
for base in (3,2):
  for k in (5,10,20,30,40,60,80):
    c=base**k; a=1; b=c-1
    E=pari.ellminimalmodel(pari.ellinit([0,b-a,0,-a*b,0])); gr=pari.ellglobalred(E)
    N=int(gr[0]); tam=int(gr[2]); D=E[11]
    fa=pari.factor(N); sv=sum(math.log(max(1,int(pari.valuation(D,fa[0][i])))) for i in range(len(fa[0])))
    print(f"{base}^k | {k} | {math.log(c):.1f} | {math.log(N):.1f} | {math.log(tam):.2f} | {sv:.2f} | {math.log(tam)/math.log(c):.3f}")
