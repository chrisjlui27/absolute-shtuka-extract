# Is the mutual-information table P = I (the flat reading, q = 1/2) consistent with the same rules?
import numpy as np, math
exec(open('bn.py').read().split('H=Hrow(Lab)')[0])
H=Hrow(Lab); JH=np.load('JH.npy'); N=len(H)
I=H[:,None]+H[None,:]-JH; sq=np.sqrt(H[:,None]*H[None,:])
D=np.arccos(np.clip(I/sq,-1,1))
tri=0
for k in range(N):
    tri=max(tri,(D-(D[:,k:k+1]+D[k:k+1,:])).max())
c=lambda k:np.array([(e>>k)&1 for e in range(8)])
def canon(v):
    m={}; return tuple(m.setdefault(x,len(m)) for x in v)
key={tuple(r):k for k,r in enumerate(Lab)}
indep=np.abs(JH-H[:,None]-H[None,:])<1e-9; np.fill_diagonal(indep,False)
S=[]
for i,j in zip(*np.nonzero(np.triu(indep,1))):
    k=key.get(canon(Lab[i]*16+Lab[j]))
    if k is not None: S.append((i,j,k))
S=np.array(S)
sup=(I[:,S[:,0]]+I[:,S[:,1]]-I[:,S[:,2]]).max()
cxy=np.maximum(JH-H[None,:],0); cyx=np.maximum(JH-H[:,None],0)
LA=(H[:,None]*H[None,:]-np.sqrt(H[:,None]*H[None,:]*cxy*cyx))/JH
print('MI table: link triangle violation (rad)',tri,'superadditivity violation',sup,'min I - ThmA',(I-LA).min())
