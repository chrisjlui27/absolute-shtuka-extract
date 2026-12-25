import itertools, json, math
import numpy as np
exec(open('link_triangles.py').read().split("types=set()")[0])
n=len(P)
TT={}
def tp(i,j):
    if i==j: return 'same'
    if (i,j) not in TT: TT[i,j]=TT[j,i]=ptype(P[i],P[j])
    return TT[i,j]
def canonm(l): m={};return tuple(m.setdefault(v,len(m)) for v in l)
def canonb(x): return tuple(x) if x[0]==1 else tuple(1-v for v in x)
mcan={canonm(P[i][1]):i for i in range(35,140)}; bcan={canonb(P[i][1]):i for i in range(35)}
Hy=lambda y: 1.0 if P[y][0]=='b' else 2.0
# frames: triples of bits that jointly generate E
frames=[]
for i,j,k in itertools.combinations(range(35),3):
    if len(set(zip(P[i][1],P[j][1],P[k][1])))==8: frames.append((i,j,k))
print('frames',len(frames))
vecs=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)]
def point(fr,v):
    idx=[fr[t] for t in range(3) if v[t]]
    if len(idx)==1: return idx[0]
    if len(idx)==2: return mcan[canonm(list(zip(P[idx[0]][1],P[idx[1]][1])))]
    return None
# combos: multisets of 2 or 3 vectors (non-identical point allowed twice)
combos=[]
for k in (2,3):
    for c in itertools.combinations_with_replacement(range(6),k):
        tot=np.sum([vecs[t] for t in c],axis=0)
        t=int(tot.min()); zeta=tuple(int(x-t) for x in tot)
        if max(zeta)<=1: combos.append((c,zeta,t))
print('combos',len(combos))
cons=set()
for fr in frames:
    for c,zeta,t in combos:
        pts_=[point(fr,vecs[a]) for a in c]
        zp=point(fr,zeta) if sum(zeta)>0 else None
        if sum(zeta)==3: continue
        for y in range(n):
            lhs=tuple(sorted(tp(y,p) for p in pts_))
            rhs=tp(y,zp) if zp is not None else None
            cons.add((lhs,rhs,t,P[y][0]))
print(len(cons))
json.dump(sorted([ [list(l),r,t,yy] for l,r,t,yy in cons],key=str),open('framecons.json','w'))
