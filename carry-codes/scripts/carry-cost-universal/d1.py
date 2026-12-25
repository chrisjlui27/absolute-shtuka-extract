# minimal-rank tensor from the (B,C) flattening of the Fano dependency: two optimal decompositions with non-liftable union
import json
from configs import fano
from search1 import mat
from gf2 import Basis
from lstar import lstar_test
P,d=fano()
pts=sorted(set((y,z) for x,y,z in P))
print("distinct (B,C) points",len(pts))
ok,basis,U=lstar_test(pts,7,7)
others=[u for mk,u in U]
# Q: start with others, extend by basis elements
B=Basis(); Q=[]
for u in others+basis:
    if B.add(mat(u[0],u[1],7)): Q.append(u)
print("|P|=",len(basis),"|Q|=",len(Q),"|P∪Q|=",len(set(basis)|set(Q)))
ok2,_,_=lstar_test(basis+Q,7,7)
json.dump({"P":basis,"Q":Q},open("PQ77.json","w"))
