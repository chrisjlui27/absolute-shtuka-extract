# L* counterexample: W = span of B⊗C slices of the Fano dependency (7x7 matrices)
from gf2 import Basis
from search1 import mat
from wlift import solve
from configs import fano
P,d=fano(); a=b=7
Ms=[(y,z) for (x,y,z) in P]   # rank-one matrices y z^T
# rank-one basis of W among Ms, with expressions
B=Basis(); basis=[]; 
for (y,z) in Ms:
    m=mat(y,z,b)
    if B.add(m): basis.append((y,z))
print("dim W =",len(basis))
G=[mat(y,z,b) for y,z in basis]
# express others in basis via tracked elimination
import itertools
piv={}  # pivot -> (vec, mask)
for i,g in enumerate(G):
    v,mk=g,1<<i
    for h in sorted(piv,reverse=True):
        if v>>h&1: v^=piv[h][0]; mk^=piv[h][1]
    piv[v.bit_length()-1]=(v,mk)
def express(m):
    v,mk=m,0
    while v:
        h=v.bit_length()-1; v^=piv[h][0]; mk^=piv[h][1]
    return mk
U=[]
for (y,z) in set(Ms):
    mk=express(mat(y,z,b))
    if bin(mk).count('1')>1: U.append((mk,(y,z)))
print("other rank-one points among the 49:",len(U))
print("lift exists containing all 49:",solve(basis,U,a,b))
