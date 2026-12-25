# Horizontal link of the S8-orbit points (35 bits, 105 matchings) on E uniform mod 8.
# Each point y has mass H(y) (=<y,I(E)>), horizontal part with h(a,b)=<a,b>-H_aH_b/3.
# All horizontal norms^2 = 2/3, so cos(angle) = 1.5*h. Spherical triangle inequality must hold.
import itertools, math
from collections import Counter
pts=range(8)
bits=[]
for A in itertools.combinations(pts,4):
    if 0 in A: bits.append(tuple(1 if i in A else 0 for i in pts))
def matchings(s):
    if not s: yield []; return
    a=s[0]
    for b in s[1:]:
        rest=[x for x in s if x not in (a,b)]
        for m in matchings(rest): yield [(a,b)]+m
M=[]
for m in matchings(list(pts)):
    lab=[0]*8
    for k,(a,b) in enumerate(m): lab[a]=k; lab[b]=k
    M.append(tuple(lab))
P=[('b',x) for x in bits]+[('m',x) for x in M]
print(len(bits),len(M))
def H(lab):
    c=Counter(lab); return -sum(v/8*math.log2(v/8) for v in c.values())
def I(a,b): return H(a)+H(b)-H(list(zip(a,b)))
def ptype(p,q):
    (ta,a),(tb,b)=p,q
    i=round(I(a,b),4)
    key=tuple(sorted([ta,tb]))
    if key==('b','b'): return {1.0:'bb_same',0.0:'bb_ind',0.1887:'bb_r'}[i]
    if key==('b','m'): return {1.0:'bm_fun',0.0:'bm_ind',0.5:'bm_q'}[i]
    # matching-matching: cycle type of union
    if i==2.0: return 'mm_same'
    if i==1.5: return 'mm_211'
    if i==1.0:
        # {2,2} or carry {4}: distinguish by GK (connected components of union graph)
        g={}
        for k in pts:
            g.setdefault(('a',a[k]),set()).add(('b',b[k])); g.setdefault(('b',b[k]),set()).add(('a',a[k]))
        seen=set(); comp=0
        for v in g:
            if v in seen: continue
            comp+=1; st=[v]
            while st:
                x=st.pop()
                if x in seen: continue
                seen.add(x); st.extend(g[x])
        return 'mm_22' if comp==2 else 'mm_4'
    if i==1.25: return 'mm_31'
    raise Exception(i)
types=set(); tri=Counter()
n=len(P)
T={}
for i in range(n):
    for j in range(i+1,n):
        T[i,j]=T[j,i]=ptype(P[i],P[j])
for i in range(n):
    for j in range(i+1,n):
        for k in range(j+1,n):
            tri[tuple(sorted([T[i,j],T[j,k],T[i,k]]))]+=1
print(len(tri))
import json
json.dump([list(t) for t in tri], open('tri_types.json','w'))
for t,c in sorted(tri.items()): print(t,c)
