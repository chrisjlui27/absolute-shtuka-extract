# search universal equivariant correction T(kappa) for the 2-site case
import numpy as np, itertools, random
def kernels(K):
    n,m=K.shape
    L=[b for b in itertools.product([0,1],repeat=n) if not (np.array(b)@K%2).any()]
    R=[c for c in itertools.product([0,1],repeat=m) if not (K@np.array(c)%2).any()]
    return L,R
def features(K):
    n,m=K.shape; J=np.ones((n,m),int)
    r=K.sum(1); c=K.sum(0)
    F={}
    F['1']=J; F['k']=K
    F['r']=np.outer(r%2,np.ones(m,int)); F['c']=np.outer(np.ones(n,int),c%2)
    F['r2']=np.outer((r//2)%2,np.ones(m,int)); F['c2']=np.outer(np.ones(n,int),(c//2)%2)
    F['rc']=np.outer(r%2,c%2)
    F['kr']=K*F['r']; F['kc']=K*F['c']; F['kr2']=K*F['r2']; F['kc2']=K*F['c2']
    M=K@K.T@K
    F['kkk']=M%2; F['kkk2']=(M//2)%2
    F['kkk_k']=(M*K)%2
    P=K@K.T; Q=K.T@K
    F['P1']=(P@J)%2; F['Q1']=(J@Q)%2
    F['diagPk']=(np.diag(P)[:,None]*K)%2
    F['n']= J*(n%2); F['m']=J*(m%2)
    F['tot2']=J*((K.sum()//2)%2); F['tot']=J*(K.sum()%2)
    return F
def constraints(K):
    L,R=kernels(K); rows=[]
    for b in L:
        for c in R:
            if not any(b) or not any(c): continue
            eta=(np.array(b)@K@np.array(c)//2)%2
            rows.append((np.outer(b,c),eta))
    return rows
random.seed(0); np.random.seed(0)
names=list(features(np.eye(2,dtype=int)).keys())
A=[];y=[]
for t in range(3000):
    n,m=random.choice([(2,2),(2,3),(3,3),(3,4),(4,4)])
    K=(np.random.rand(n,m)<random.choice([.4,.6,.8])).astype(int)
    F=features(K)
    for BC,eta in constraints(K):
        A.append([int((F[nm]*BC).sum()%2) for nm in names]); y.append(int(eta))
A=np.array(A)%2; y=np.array(y)
# solve A x = y over F2
M=np.concatenate([A,y[:,None]],1)%2
rows,cols=M.shape; r=0; piv=[]
for col in range(cols-1):
    p=None
    for i in range(r,rows):
        if M[i,col]: p=i;break
    if p is None: continue
    M[[r,p]]=M[[p,r]]
    for i in range(rows):
        if i!=r and M[i,col]: M[i]^=M[r]
    piv.append(col); r+=1
incons=any((M[i,:-1]==0).all() and M[i,-1] for i in range(rows))
print("constraints",len(y),"inconsistent" if incons else "SOLVABLE")
if not incons:
    print({names[c]:int(M[i,-1]) for i,c in enumerate(piv)})
