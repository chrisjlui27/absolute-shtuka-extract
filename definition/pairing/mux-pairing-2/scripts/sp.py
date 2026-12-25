# Shortest-path pseudo-model on all partitions of 8 outcomes:
# d = graph metric with exact nested edges (angle acos sqrt(H(A)/H(B))), P = cos(d) sqrt(H H').
import numpy as np, math, time, sys
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import shortest_path
exec(open('bn.py').read().split('H=Hrow(Lab)')[0])
H=Hrow(Lab)
t=time.time()
JH=np.empty((N,N))
for i in range(N): JH[i]=Hrow(Lab[i][None,:]*16+Lab)
print('joints',time.time()-t,flush=True)
eps=1e-9
nest=np.abs(JH-H[None,:])<eps; np.fill_diagonal(nest,False)   # i function of j
ii,jj=np.nonzero(nest)
w=np.arccos(np.sqrt(H[ii]/H[jj]))
G=csr_matrix((np.concatenate([w,w]),(np.concatenate([ii,jj]),np.concatenate([jj,ii]))),shape=(N,N))
D=shortest_path(G,method='D',directed=False)
print('apsp',time.time()-t,flush=True)
D=np.minimum(D,math.pi)
P=np.cos(D)*np.sqrt(H[:,None]*H[None,:])
I=H[:,None]+H[None,:]-JH
c=lambda k:np.array([(e>>k)&1 for e in range(8)])
def canon(v):
    m={}; return tuple(m.setdefault(x,len(m)) for x in v)
idx={p:i for i,p in enumerate(PS)}
a=idx[canon(np.where(c(0)==0,c(1),c(2)))]; b=idx[canon(c(0)*2+c(1))]
print('q table',P[a,b])
indep=np.abs(JH-H[:,None]-H[None,:])<eps; np.fill_diagonal(indep,False)
print('indep pairs',indep.sum()//2,'max |P| on indep',np.abs(P[indep]).max())
print('max P - I',(P-I).max())
cxy=np.maximum(JH-H[None,:],0); cyx=np.maximum(JH-H[:,None],0)
LA=(H[:,None]*H[None,:]-np.sqrt(H[:,None]*H[None,:]*cxy*cyx))/JH
print('min P - ThmA',(P-LA).min())
# superadditivity over independent splits k = i v j
key={tuple(r):k for k,r in enumerate(Lab)}
viol=0;worst=0;cnt=0
iu,ju=np.nonzero(np.triu(indep,1))
for i,j in zip(iu,ju):
    k=key.get(canon(Lab[i]*16+Lab[j]))
    if k is None: continue
    cnt+=1
    d=P[:,i]+P[:,j]-P[:,k]
    m=d.max()
    if m>1e-9: viol+=1; worst=max(worst,m)
print('splits',cnt,'violated',viol,'worst',worst)
np.save('P.npy',P); np.save('JH.npy',JH)
