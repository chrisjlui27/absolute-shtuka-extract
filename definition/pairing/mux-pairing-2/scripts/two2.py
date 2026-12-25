# Two-copy angle closure (R1 nested-angle Dijkstra + R2 superadditivity over independent splits)
# on a restricted family of partitions of 64 outcomes (two copies of 3 fair bits).
import numpy as np, math, heapq, itertools, time, sys
t0=time.time()
O=np.arange(64)
bit=lambda e,k:(e>>k)&1
def copy(j):
    c=[bit(O,3*j+k) for k in range(3)]
    m=np.where(c[0]==0,c[1],c[2]); return c+[m]
A=copy(0);B=copy(1)
base=A+B                       # 8 per-copy bits
cross=[a^b for a in A for b in B]
extra=[ (A[0]&B[0]) , A[3]^B[3]^A[0], A[0]^B[0]^A[1]]
D=base+cross+extra
fam={}
def canon(lab):
    _,inv=np.unique(lab,return_inverse=True)
    # canonical by first occurrence
    first={};out=np.empty(64,dtype=np.int64)
    for i,v in enumerate(inv):
        out[i]=first.setdefault(v,len(first))
    return tuple(out)
def add(cols):
    lab=np.zeros(64,dtype=np.int64)
    for c in cols: lab=lab*2+c
    k=canon(lab)
    if len(set(k))>1: fam.setdefault(k,None)
K=int(sys.argv[1]) if len(sys.argv)>1 else 3
X=D[8:]
for r in range(0,9):
    for S in itertools.combinations(range(8),r):
        for tr in range(0,K+1):
            if r+tr==0 or (tr>=2 and r>2): continue
            for T in itertools.combinations(range(len(X)),tr):
                add([base[i] for i in S]+[X[i] for i in T])
PS=list(fam); N=len(PS); Lab=np.array(PS); print('family',N,time.time()-t0,flush=True)
def Hrows(lab):
    s=np.sort(lab,axis=1); brk=np.ones_like(s,dtype=bool); brk[:,1:]=s[:,1:]!=s[:,:-1]
    out=np.empty(len(lab))
    r,cidx=np.nonzero(brk)
    # counts per run
    pos=np.flatnonzero(brk.ravel()); ln=np.diff(np.append(pos,brk.size))
    p=ln/64; e=-(p*np.log2(p)); out=np.bincount(r,weights=e,minlength=len(lab)); return out
H=Hrows(Lab)
JH=np.empty((N,N))
for i in range(N): JH[i]=Hrows(Lab[i][None,:]*64+Lab)
print('joints',time.time()-t0,flush=True)
idx={p:i for i,p in enumerate(PS)}
def find(cols):
    lab=np.zeros(64,dtype=np.int64)
    for c in cols: lab=lab*2+c
    return idx[canon(lab)]
src=find([A[3],B[3]]); dst=find([A[0],A[1],B[0],B[1]])
print('H src dst',H[src],H[dst])
eps=1e-9
nested=(np.abs(JH-H[None,:])<eps)   # nested[i,j]: i function of j
np.fill_diagonal(nested,False)
# R2 splits: b = join(i,j) in family with i,j independent
key={}
splits=[[] for _ in range(N)]
indep=np.abs(JH-H[:,None]-H[None,:])<eps
ii,jj=np.nonzero(np.triu(indep,1))
for i,j in zip(ii,jj):
    k=idx.get(canon(Lab[i]*64+Lab[j]))
    if k is not None: splits[k].append((i,j))
print('splits',sum(map(len,splits)),time.time()-t0,flush=True)
nb=[[] for _ in range(N)]
for i,j in zip(*np.nonzero(nested)):
    w=math.acos(min(1,math.sqrt(H[i]/H[j]))); nb[i].append((j,w)); nb[j].append((i,w))
L=np.full(N,-np.inf); L[src]=H[src]
for it in range(30):
    old=L.copy()
    th=np.full(N,9.0)
    ok=L>-np.inf
    th[ok]=np.arccos(np.clip(L[ok]/np.sqrt(H[ok]*H[src]),-1,1))
    pq=[(th[i],i) for i in np.flatnonzero(ok)]; heapq.heapify(pq)
    while pq:
        d,u=heapq.heappop(pq)
        if d>th[u]: continue
        for v,w in nb[u]:
            if d+w<th[v]-1e-15: th[v]=d+w; heapq.heappush(pq,(d+w,v))
    m=th<math.pi
    L[m]=np.maximum(L[m],np.cos(th[m])*np.sqrt(H[m]*H[src]))
    for b in range(N):
        for (i,j) in splits[b]:
            if L[i]+L[j]>L[b]+1e-12: L[b]=L[i]+L[j]
    if np.allclose(np.nan_to_num(old,neginf=-99),np.nan_to_num(L,neginf=-99)): break
print('iterations',it,'2q >=',L[dst],'q >=',L[dst]/2, time.time()-t0)
