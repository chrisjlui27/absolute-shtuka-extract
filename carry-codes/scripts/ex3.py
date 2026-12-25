import itertools
from slab import tens, kernel, rank
from lines3 import singular
from slab2 import sub_dim
e="002 012 021 023 031 033 100 101 110 111 121 123 200 201 203 210 211 213 231 233 301 303 312 313 322 323 330 332 333"
P=[[[0]*4 for j in range(4)] for i in range(4)]
for t in e.split(): P[int(t[0])][int(t[1])][int(t[2])]=1
n=4
S=[(a,b,c) for a in range(1,16) for b in range(1,16) for c in range(1,16) if singular(P,a,b,c,4,4,4)]
T=[(i,tens(*p,4,4,4)) for i,p in enumerate(S)]
full=kernel(T)
sl=[]
for f in range(3):
    for U in sub_dim(4,2):
        sl+=kernel([(i,t) for i,t in T if S[i][f] in U])
print(len(S),len(full),rank(sl))
# find min weight dependency not in span(sl)
base=rank(sl)
best=None
# enumerate combos of the full kernel basis (17 -> 2^17) to find min weight outside
import math
fb=full
for mask in range(1,1<<len(fb)):
    v=0
    for i in range(len(fb)):
        if mask>>i&1: v^=fb[i]
    w=bin(v).count('1')
    if best and w>=best[0]: continue
    if rank(sl+[v])>base: best=(w,v)
w,v=best
pts=[S[i] for i in range(len(S)) if v>>i&1]
def s(x): return ''.join(str(x>>i&1) for i in range(4))
print("min weight",w)
for a,b,c in pts: print(s(a),s(b),s(c))
