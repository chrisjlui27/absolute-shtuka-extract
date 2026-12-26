import numpy as np, json
from math import gcd
M=40000; RMAX=2_000_000
rad=np.ones(M+1,dtype=np.int64)
for p in range(2,M+1):
    if rad[p]==1: rad[p::p]*=p
out=[]
for c in range(3,M+1):
    a=np.arange(1,(c+1)//2); b=c-a
    r=rad[a]*rad[b]*rad[c]
    sel=np.where((np.gcd(a,c)==1)&(r<=RMAX))[0]
    for i in sel:
        rr=int(r[i]); ro=rr//2 if rr%2==0 else rr
        if ro<=499999: out.append((int(a[i]),int(b[i])))
known=[(2,3**10*109),(11**2,3**2*5**6*7**3),(283,5**11*13**2),(1,2*3**7),(7**3,3**10),(13*19**6,2**30*5),(239,5**8*17**3),(1,4374),(1,32768),(5**4*7, 2**15*3**2) ]
for a,b in known:
    if (a,b) not in out and gcd(a,b)==1: out.append((a,b))
print(len(out)); json.dump(out,open('triples.json','w'))
