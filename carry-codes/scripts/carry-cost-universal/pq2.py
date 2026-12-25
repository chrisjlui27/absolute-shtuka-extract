import itertools
from lstar import *
from search1 import mat
from gf2 import Basis
par=lambda v: bin(v).count('1')&1
pts=range(1,8)
perp={q:[a for a in range(1,8) if par(a&q)==0] for q in pts}
Lof={a:sum(1<<(p-1) for p in pts if par(a&p)==0) for a in range(1,8)}
S7=[(a,Lof[a]) for a in range(1,8)]
found=[]
for ch in itertools.product(range(3),repeat=7):
    P=[];Rest=[]
    for qi,q in enumerate(pts):
        for k,a in enumerate(perp[q]):
            (Rest if k==ch[qi] else P).append((a,1<<(q-1)))
    Q=Rest+S7
    B=Basis()
    if all(B.add(mat(x,y,7)) for x,y in Q):
        found.append((P,Q))
print("splittings of the 28 points into two bases:",len(found))
if found:
    P,Q=found[0]; ok,_,_=lstar_test(P+Q,3,7); print(P); print(Q)
    import json; json.dump(found[0],open('PQ.json','w'))
