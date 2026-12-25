# Row-wise fixpoint: lower bounds L(m, B) on <I(m), I(B)> (bits) from
#  (R1) Alexandrov angle triangle inequality along exact nested edges,
#  (R2) superadditivity over independent splits B = B1 v B2 (H(B)=H(B1)+H(B2)).
import numpy as np, math, heapq, sys
exec(open('angles.py').read().split('# adjacency')[0])
N=len(PS); Lab=np.array(PS)
def code(lab):  # canonical code: for each point the first point in its block
    co=(lab[:,:,None]==lab[:,None,:]); return co.argmax(axis=2)
codes=code(Lab); key={tuple(r):i for i,r in enumerate(codes)}
splits=[[] for _ in range(N)]
for i in range(1,N):
    if Hs[i]==0: continue
    jl=Lab[i][None,:]*8+Lab            # join labels with every partition
    jc=code(jl)
    jidx=np.array([key[tuple(r)] for r in jc])
    ok=np.abs(Hs[jidx]-Hs[i]-Hs)<1e-9
    ok&=(Hs>0)&(jidx!=i)&(np.arange(N)>i)
    for j in np.nonzero(ok)[0]: splits[jidx[j]].append((i,j))
print('independent splits',sum(map(len,splits)),flush=True)
nested=[[] for _ in range(N)]
for i in nz:
    for j in nz:
        if i!=j and Hs[i]<Hs[j] and coarser(PS[i],PS[j]):
            w=math.acos(min(1,math.sqrt(Hs[i]/Hs[j]))); nested[i].append((j,w)); nested[j].append((i,w))
def run(src):
    L=np.full(N,-np.inf); L[src]=Hs[src]
    for i in nz:
        if coarser(PS[i],PS[src]) or coarser(PS[src],PS[i]): L[i]=min(Hs[i],Hs[src])
    for it in range(50):
        old=L.copy()
        # R1: Dijkstra in angle space seeded with current bounds
        th=np.full(N,9.0)
        for i in nz:
            if L[i]>-np.inf: th[i]=math.acos(max(-1,min(1,L[i]/math.sqrt(Hs[i]*Hs[src]))))
        pq=[(th[i],i) for i in nz if th[i]<9]; heapq.heapify(pq)
        while pq:
            d,u=heapq.heappop(pq)
            if d>th[u]: continue
            for v,w in nested[u]:
                if d+w<th[v]: th[v]=d+w; heapq.heappush(pq,(d+w,v))
        for i in nz:
            if th[i]<math.pi: L[i]=max(L[i],math.cos(th[i])*math.sqrt(Hs[i]*Hs[src]))
        # R2
        for b in nz:
            for (i,j) in splits[b]:
                if L[i]>-np.inf and L[j]>-np.inf and L[i]+L[j]>L[b]+1e-12: L[b]=L[i]+L[j]
        if np.allclose(np.nan_to_num(old,neginf=-99),np.nan_to_num(L,neginf=-99)): break
    return L
L=run(src); print('MUX q >=',L[dst])
