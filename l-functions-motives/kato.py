import cypari2, math
pari=cypari2.Pari()
T=[(1,8,9),(1,48,49),(1,80,81),(1,224,225),(1,242,243),(5,27,32),(1,2400,2401),(1,4374,4375),(3,125,128),(1,512,513),
   (2,3**10*109,23**5),(7**3,3**10,2**11*29),(11**2,3**2*5**6*7**3,2**21*23),(1,63,64),(1,6655,6656),(17,64,81),(1,2**15,2**15+1),(3,13,16),(7,9,16),(1,26,27),
   (1,10**6,10**6+1),(1,3**20,3**20+1),(5**7,2**30,5**7+2**30),(101,2**40,2**40+101),(1234567,7654321,8888888)]
print("a+b=c | log c | 2h_F=-log area | (1/6)log H | log|Dmin| | 2h_F - log c | 2h_F-(1/6)logH")
for a,b,c in T:
    if math.gcd(a,b)!=1: continue
    E=pari(f"ellinit(ellminimalmodel(ellinit([0,{b-a},0,{-a*b},0])))")
    area=float(pari("(E)->E.area")(E)); h2=-math.log(area)
    c4=int(E[9]); c6=int(E[10]); D=abs(int(E[11])); H=max(abs(c4)**3,c6**2)
    print(f"{a}+{b}={c} | {math.log(c):.3f} | {h2:.3f} | {math.log(H)/6:.3f} | {math.log(D):.2f} | {h2-math.log(c):+.3f} | {h2-math.log(H)/6:+.3f}")
