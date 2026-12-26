import numpy as np, sys
from cand import *
from collections import defaultdict
rng=np.random.default_rng(int(sys.argv[2]))
mode=sys.argv[1]
r=e45=None
def onehot(v,m=7): return vec(v,m).astype(int)
cands=[]
if mode=='92':
    x,y=1,1
    for i in range(46):
        a,b,_=P[i]
        cands.append(XYvec(np.outer(onehot(a),onehot(x)),np.outer(onehot(b),onehot(y))))
        cands.append(XYvec(np.outer(onehot(x),onehot(a)),np.outer(onehot(y),onehot(b))))
elif mode in ('trip','tripa'):
    k=int(sys.argv[3])  # group size
    grp=defaultdict(list)
    for i,(a,b,_) in enumerate(P): grp[b if mode=='trip' else a].append(i)
    for key,G in grp.items():
        for s in range(0,len(G),k):
            T=G[s:s+k]
            for side in (0,1):
                if mode=='trip':
                    X=np.zeros((7,7),int); y=rng.integers(0,2,7)
                    for i in T:
                        x=rng.integers(0,2,7); X+= np.outer(onehot(P[i][0]),x) if side==0 else np.outer(x,onehot(P[i][0]))
                    Y=np.outer(onehot(key),y) if side==0 else np.outer(y,onehot(key))
                else:
                    Y=np.zeros((7,7),int); x=rng.integers(0,2,7)
                    for i in T:
                        y=rng.integers(0,2,7); Y+= np.outer(onehot(P[i][1]),y) if side==0 else np.outer(y,onehot(P[i][1]))
                    X=np.outer(onehot(key),x) if side==0 else np.outer(x,onehot(key))
                cands.append(XYvec(X%2,Y%2))
print(mode,len(cands))
write(cands,f'cand_{mode}_{sys.argv[2]}_{sys.argv[3] if len(sys.argv)>3 else ""}.txt')
