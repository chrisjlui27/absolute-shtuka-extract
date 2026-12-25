import random,sys,itertools
from lstar import *
from search1 import mat
from gf2 import Basis
from pq import R1
rng=random.Random(int(sys.argv[1]))
S=R1[:]; rng.shuffle(S)
assert not lstar_test(S,3,7,verbose=False)[0]
i=0
while i<len(S):
    T=S[:i]+S[i+1:]
    if not lstar_test(T,3,7,verbose=False)[0]: S=T
    else: i+=1
print("minimal failing set size",len(S))
# rank of S
B=Basis(); r=sum(B.add(mat(x,y,7)) for x,y in S); print("rank",r)
# greedy partition into 2 independent sets (matroid partition via simple augmenting brute: try random orders)
def two_indep(S,tries=2000):
    for t in range(tries):
        order=S[:]; rng.shuffle(order); B1=Basis();B2=Basis();I1=[];I2=[];ok=True
        for u in order:
            m=mat(u[0],u[1],7)
            if B1.reduce(m): B1.add(m);I1.append(u)
            elif B2.reduce(m): B2.add(m);I2.append(u)
            else: ok=False;break
        if ok: return I1,I2
    return None
print("two-independent cover:",two_indep(S) is not None)
print(S)
