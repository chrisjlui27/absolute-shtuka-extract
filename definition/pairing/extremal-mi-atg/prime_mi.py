# MI between prime legs of coprime triples a+b=c (a<b, c<=N): all triples vs low-radical (high quality) ones.
# Leg X_p = (min(v_p(a),3), min(v_p(b),3), min(v_p(c),3)).  Natural logs; plug-in MI with shuffle baseline.
import numpy as np, math
N=3000
spf=np.arange(N+1); 
for i in range(2,int(N**.5)+1):
    if spf[i]==i: spf[i*i::i]=np.where(spf[i*i::i]==np.arange(i*i,N+1,i),i,spf[i*i::i])
rad=np.ones(N+1,dtype=np.int64)
for n in range(2,N+1):
    m=n;r=1
    while m>1:
        p=spf[m]; r*=p
        while m%p==0: m//=p
    rad[n]=r
def v(x,p):
    k=(x%p==0).astype(int); y=x//p
    for _ in range(2): z=(y%p==0)&(k>0); k+=z; y=np.where(z,y//p,y)
    return k
A=[];B=[]
for c in range(3,N+1):
    a=np.arange(1,(c+1)//2); a=a[np.gcd(a,c)==1]; A.append(a); B.append(np.full(len(a),c))
a=np.concatenate(A); c=np.concatenate(B); b=c-a
q=np.log(c)/np.log(rad[a]*rad[b]*rad[c].astype(float))
P=[2,3,5,7]
X={p:v(a,p)*16+v(b,p)*4+v(c,p) for p in P}
def mi(x,y):
    _,xi=np.unique(x,return_inverse=True);_,yi=np.unique(y,return_inverse=True)
    J=np.zeros((xi.max()+1,yi.max()+1)); np.add.at(J,(xi,yi),1); J/=J.sum()
    px=J.sum(1,keepdims=True);py=J.sum(0,keepdims=True); m=J>0
    return float(np.sum(J[m]*np.log(J[m]/(px@py)[m])))
rng=np.random.default_rng(0)
print("triples:",len(a))
for lab,mask in [("all",np.ones(len(a),bool)),("q>0.8",q>0.8),("q>0.9",q>0.9),("q>1",q>1)]:
    n=mask.sum(); out=[]
    for i in range(len(P)):
        for j in range(i+1,len(P)):
            x=X[P[i]][mask];y=X[P[j]][mask]
            base=np.mean([mi(x,rng.permutation(y)) for _ in range(20)])
            out.append(f"I({P[i]};{P[j]})={mi(x,y):.4f}[shuf {base:.4f}]")
    print(f"{lab:6s} n={n:8d} "+" ".join(out))
