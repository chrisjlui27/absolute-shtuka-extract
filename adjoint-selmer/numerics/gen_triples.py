import numpy as np, json, random, re
from math import gcd, log
M=20000
rad=np.ones(M+1,dtype=np.int64)
for p in range(2,M+1):
    if rad[p]==1:  # prime
        rad[p::p]*=p
frey=[]
for line in open('/mnt/project-files/research/l-functions-motives/frey-out.txt'):
    m=re.match(r'^(\d+) (\d+) (\d+) \|',line)
    if m: frey.append((int(m.group(1)),int(m.group(2))))
hq=[]
for c in range(3,M+1):
    a=np.arange(1,(c+1)//2)
    b=c-a
    g=np.gcd(a,c)==1
    r=rad[a]*rad[b]*rad[c]
    q=np.log(c)/np.log(r.astype(float))
    sel=np.where(g&(q>1.2))[0]
    for i in sel: hq.append((int(a[i]),int(b[i]),float(q[i])))
known=[(2,3**10*109,23**5),(11**2,3**2*5**6*7**3,2**21*23),(283,5**11*13**2,2**8*3**8*17**3),
       (1,2*3**7,5**4*7),(7**3,3**10,2**11*29),(13*19**6,2**30*5,3**13*11**2*31),(239,5**8*17**3,2**10*37**4),
       (1,5*127*3**7, None),(5**3*... if False else 1, 1, None)]
kn=[]
for a,b,c in known:
    if c is not None and a+b==c: kn.append((a,b))
    elif c is not None: print("bad",a,b,c)
random.seed(1)
ordin=set()
while len(ordin)<150:
    c=random.randint(20,3000); a=random.randint(1,c//2)
    if gcd(a,c)==1:
        q=log(c)/log(rad[a]*rad[c-a]*rad[c])
        if q<1: ordin.add((a,c-a))
print(len(frey),len(hq),len(kn))
json.dump(dict(frey=frey,hq=[(a,b) for a,b,q in hq],known=kn,ordinary=sorted(ordin)),open('triples.json','w'))
print(sorted(hq,key=lambda t:-t[2])[:15])
