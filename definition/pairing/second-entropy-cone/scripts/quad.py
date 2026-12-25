import numpy as np, math, itertools, json
exec(open('link_triangles.py').read().split("types=set()")[0])
names=['same','bb_ind','bb_r','bm_fun','bm_ind','bm_q','mm_211','mm_22','mm_31','mm_4']
idx={t:i for i,t in enumerate(names)}
n=len(P)
Tm=np.zeros((n,n),dtype=np.int8)
for i in range(n):
    for j in range(n):
        Tm[i,j]=0 if i==j else idx[ptype(P[i],P[j])]
quads=set()
for a in [0,35]:
    for b in range(n):
        tab=Tm[a,b]
        # vectorize over c,d
        C,D=np.meshgrid(np.arange(n),np.arange(n),indexing='ij')
        arr=np.stack([np.full(C.shape,tab),Tm[C,D],Tm[a,C],Tm[a,D],Tm[b,C],Tm[b,D]],-1).reshape(-1,6)
        u=np.unique(arr,axis=0)
        quads.update(map(tuple,u.tolist()))
print(len(quads))
json.dump(sorted(quads),open('quads.json','w'))
