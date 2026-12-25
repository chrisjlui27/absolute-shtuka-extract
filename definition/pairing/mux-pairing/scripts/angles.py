# Angle-graph lower bound for the MUX pairing q on the 8-outcome space.
# Nodes: partitions of {0..7}. Exact angles for nested pairs A <= B (A coarser):
# cos = sqrt(H(A)/H(B)). Alexandrov angles obey the triangle inequality, so the
# shortest path in this graph bounds angle(m, Y) above, hence q below.
import numpy as np, math, heapq, sys
from collections import Counter
O=range(8)
def canon(P):
    m={}; return tuple(m.setdefault(x,len(m)) for x in P)
def parts(n):
    res=[]
    def rec(i,cur,k):
        if i==n: res.append(tuple(cur)); return
        for b in range(k+1):
            cur.append(b); rec(i+1,cur,max(k,b+1)); cur.pop()
    rec(0,[],0); return res
PS=parts(8); idx={p:i for i,p in enumerate(PS)}
def H(P): return -sum(c/8*math.log2(c/8) for c in Counter(P).values())
Hs=np.array([H(p) for p in PS])
def coarser(A,B): # A function of B
    d={}
    for a,b in zip(A,B):
        if d.setdefault(b,a)!=a: return False
    return True
c=lambda k:[(e>>k)&1 for e in O]
def J(*fs): return canon(list(zip(*fs)))
mux=canon([c(1)[e] if c(0)[e]==0 else c(2)[e] for e in O])
Y=J(c(0),c(1))
src,dst=idx[mux],idx[Y]
nz=[i for i in range(len(PS)) if Hs[i]>0]
# adjacency of nested pairs (A coarser than B), angle weight
adj={i:[] for i in nz}
blocks=[ [frozenset(j for j in O if p[j]==b) for b in set(p)] for p in PS]
for i in nz:
    for j in nz:
        if i!=j and Hs[i]<Hs[j] and coarser(PS[i],PS[j]):
            w=math.acos(min(1,math.sqrt(Hs[i]/Hs[j])))
            adj[i].append((j,w)); adj[j].append((i,w))
dist={src:0}; pq=[(0,src)]; prev={}
while pq:
    d,u=heapq.heappop(pq)
    if d>dist.get(u,9): continue
    if u==dst: break
    for v,w in adj[u]:
        if d+w<dist.get(v,9): dist[v]=d+w; prev[v]=u; heapq.heappush(pq,(d+w,v))
ang=dist[dst]; path=[dst]
while path[-1]!=src: path.append(prev[path[-1]])
print('angle bound (deg)',math.degrees(ang),'cos',math.cos(ang))
print('q >=',math.cos(ang)*math.sqrt(Hs[src]*Hs[dst]),'bits  (Thm A 0.3101, flat 0.5)')
print('path',[ (PS[i],round(Hs[i],3)) for i in reversed(path)])
