import json, numpy as np
T=[tuple(t) for t in json.load(open('D1terms.json'))['terms']]
P=T[:46];Q=T[46:]
n=46
def vec(v,n): return np.array([(v>>i)&1 for i in range(n)],np.uint8)
def rk(M):
    M=(M.copy()%2).astype(np.uint8); r=0; R,C=M.shape
    for c in range(C):
        p=np.nonzero(M[r:,c])[0]
        if p.size==0: continue
        p=p[0]+r; M[[r,p]]=M[[p,r]]
        rows=np.nonzero(M[:,c])[0]; rows=rows[rows!=r]
        M[rows]^=M[r]; r+=1
        if r==R: break
    return r
# matrices M_i in U=A⊗B (49), index a*7+b
def mat(a,b): return np.outer(vec(a,7),vec(b,7)).reshape(49)
MP=np.array([mat(a,b) for a,b,c in P]); 
print("rank W",rk(MP))
def tanmat(a,b):
    G=[]
    for s in range(7): G.append(mat(1<<s,b))
    for j in range(7): G.append(mat(a,1<<j))
    return np.array(G)
