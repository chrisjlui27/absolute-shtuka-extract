# Global fixpoint: all-pairs lower bounds on pairings for 8-outcome partitions.
# R1: link triangle inequality with ALL current pairs as edges (Floyd-Warshall on angles)
# R2: superadditivity over all independent splits.
import numpy as np, math, time
exec(open('bn.py').read().split('H=Hrow(Lab)')[0])
H=Hrow(Lab); JH=np.load('JH.npy'); P=np.load('P.npy')
N=len(H); sq=np.sqrt(H[:,None]*H[None,:])
c=lambda k:np.array([(e>>k)&1 for e in range(8)])
def canon(v):
    m={}; return tuple(m.setdefault(x,len(m)) for x in v)
idx={p:i for i,p in enumerate(PS)}
a=idx[canon(np.where(c(0)==0,c(1),c(2)))]; b=idx[canon(c(0)*2+c(1))]
eps=1e-9
indep=np.abs(JH-H[:,None]-H[None,:])<eps; np.fill_diagonal(indep,False)
key={tuple(r):k for k,r in enumerate(Lab)}
S=[]
iu,ju=np.nonzero(np.triu(indep,1))
for i,j in zip(iu,ju):
    k=key.get(canon(Lab[i]*16+Lab[j]))
    if k is not None: S.append((i,j,k))
S=np.array(S)
I=H[:,None]+H[None,:]-JH
L=P.copy()
t=time.time()
for it in range(3):
    old=L.copy()
    # R2 (repeat a few times)
    for _ in range(3):
        cand=L[:,S[:,0]]+L[:,S[:,1]]        # N x |S|
        # max over splits per target column k
        upd=np.full((N,N),-np.inf)
        np.maximum.at(upd.T, S[:,2], cand.T)
        L=np.maximum(L,upd); L=np.maximum(L,L.T)
    # R1
    D=np.arccos(np.clip(L/sq,-1,1))
    for k in range(N):
        np.minimum(D,D[:,k:k+1]+D[k:k+1,:],out=D)
    L=np.maximum(L,np.cos(np.minimum(D,np.pi))*sq)
    ch=(L-old).max()
    print(it,'q>=',L[a,b],'max change',ch,'max L-I',(L-I).max(),'indep max',L[indep].max(),time.time()-t,flush=True)
    if ch<1e-10: break
np.save('Lglob.npy',L)
# verification of the final table
Dm=np.arccos(np.clip(L/sq,-1,1))
tri=0
for k in range(0,N,1):
    v=(Dm-(Dm[:,k:k+1]+Dm[k:k+1,:])).max()
    tri=max(tri,v)
cand=L[:,S[:,0]]+L[:,S[:,1]]-L[:,S[:,2]]
print('final q',L[a,b],'triangle violation',tri,'superadd violation',cand.max(),'L-I',(L-I).max(),'indep',np.abs(L[indep]).max())
nest=np.abs(JH-H[None,:])<1e-9; np.fill_diagonal(nest,False)
print('nested exact err',np.abs(L[nest]-H[np.nonzero(nest)[0]]).max())
