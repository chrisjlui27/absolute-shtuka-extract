import random, sys
from lstar import *
from search1 import mat
par=lambda v: bin(v).count('1')&1
pts=list(range(1,8))
R1=[]  # rank-one points x⊗y of W' (3x7), y over 7 Fano points (bit p-1)
for x in range(1,8):
    L=[p for p in pts if par(x&p)==0]
    for m in range(1,8):
        y=sum(1<<(L[k]-1) for k in range(3) if m>>k&1); R1.append((x,y))
def is_basis(S):
    from gf2 import Basis
    B=Basis(); return all(B.add(mat(x,y,7)) for x,y in S) and len(S)==14
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def rand_basis():
    from gf2 import Basis
    while True:
        B=Basis(); S=[]
        for u in rng.sample(R1,len(R1)):
            if B.add(mat(u[0],u[1],7)): S.append(u)
        if len(S)==14: return S
print("rank-one points:",len(R1))
ok,_,_=lstar_test(R1,3,7)
fails=0
for t in range(200):
    P=rand_basis(); Q=rand_basis()
    ok,basis,U=lstar_test(P+Q,3,7,verbose=False)
    if not ok:
        fails+=1
        if fails<=2: print("FAIL pair",P,Q)
print("failing pairs",fails,"/200")
