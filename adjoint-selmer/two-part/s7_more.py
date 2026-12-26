import json, numpy as np, math, collections
D=json.load(open('feat.json')); R=json.load(open('R.json'))
def v(n,p):
    k=0
    while n%p==0 and n: n//=p;k+=1
    return k
ex=np.array([r['ex'] for r in R],float)
F=[]
for C,r in zip(D,R):
    a,b=C['a'],C['b'];c=a+b
    LL=sum(v(l['vD'],2) for l in C['loc'] if l['q']>2)
    LLns=sum(v(l['vD'],2) for l in C['loc'] if l['q']>2 and l['ap']==-1)
    k2=v(a*b*c,2)
    sumexp=sum(l['vD'] for l in C['loc'] if l['q']>2)
    F.append([1,r['E2'],r['Tam'],r['t2'],r['rk'],LL,LLns,k2,r['logc'],sumexp])
X=np.array(F,float); nm=['const','E2extra','Tam','t2','rank','LL=sum v2(v_q Delta)','LLnonsplit','v2(abc)','log c','sum_q v_q(Delta) odd']
def fit(cols,y=ex,Xm=X):
    b=np.linalg.lstsq(Xm[:,cols],y,rcond=None)[0];p=Xm[:,cols]@b
    print('R2=%.3f '%(1-((y-p)**2).sum()/((y-y.mean())**2).sum()),' '.join(f"{nm[c]}:{v:+.3f}" for c,v in zip(cols,b)))
fit([0,1,2,3,4,5,6,7]); fit([0,1,2,3,4,5,6,7,8]); fit([0,1,2,3,4,5,6,7,9])
k2=X[:,7]
for k in sorted(set(k2.astype(int))):
    s=k2==k
    if s.sum()>20: print("v2(abc)=",k,"n",s.sum(),"excess mean %.2f"%ex[s].mean())
# within N with all controls
g=collections.defaultdict(list)
for i,r in enumerate(R): g[r['N']].append(i)
idx=[ii for ii in g.values() if len(ii)>1]
Xd=[];yd=[]
for ii in idx:
    mx=X[ii].mean(0); my=ex[ii].mean()
    for i in ii: Xd.append(X[i]-mx); yd.append(ex[i]-my)
Xd=np.array(Xd);yd=np.array(yd)
for cols in ([1,2,3,4,5,6,7,8],[1,2,3,4,5,6,7,9],[1,2,3,4,5,6,7]):
    b=np.linalg.lstsq(Xd[:,cols],yd,rcond=None)[0];p=Xd[:,cols]@b
    print('within-N R2=%.3f '%(1-((yd-p)**2).sum()/((yd)**2).sum()),' '.join(f"{nm[c]}:{v:+.3f}" for c,v in zip(cols,b)))
