import json, numpy as np, math, collections
D=json.load(open('feat.json')); R=json.load(open('R.json'))
def v(n,p):
    k=0
    while n%p==0 and n: n//=p;k+=1
    return k
ex=np.array([r['ex'] for r in R],float)
F=[]
for C,r in zip(D,R):
    a,b=C['a'],C['b'];c=a+b; k2=v(a*b*c,2)
    LL=sum(v(l['vD'],2) for l in C['loc'] if l['q']>2)
    logexp=sum(math.log(l['vD']) for l in C['loc'] if l['q']>2)+math.log(max(k2,1))
    F.append([r['E2'],r['Tam'],r['rk'],LL,v(max(2*k2-8,1),2) if k2>4 else 0,logexp,r['logc'],r['logN']])
X=np.array(F,float); nm=['E2extra','Tam','rank','LL','v2(2k-8)','sum log exponents','log c','log N']
g=collections.defaultdict(list)
for i,r in enumerate(R): g[r['N']].append(i)
Xd=[];yd=[]
for ii in g.values():
    if len(ii)<2: continue
    mx=X[ii].mean(0); my=ex[ii].mean()
    for i in ii: Xd.append(X[i]-mx); yd.append(ex[i]-my)
Xd=np.array(Xd);yd=np.array(yd)
for cols in ([0,1,2,3,4,6],[0,1,2,3,4,5],[0,1,2,3,4,5,6]):
    b=np.linalg.lstsq(Xd[:,cols],yd,rcond=None)[0];p=Xd[:,cols]@b
    print('within-N R2=%.3f '%(1-((yd-p)**2).sum()/((yd)**2).sum()),' '.join(f"{nm[c]}:{v:+.3f}" for c,v in zip(cols,b)))
# full-sample with log N
Xf=np.column_stack([np.ones(len(X)),X])
for cols in ([0,1,2,3,4,5,6,8],[0,1,2,3,4,5,6,7,8]):
    b=np.linalg.lstsq(Xf[:,cols],ex,rcond=None)[0];p=Xf[:,cols]@b
    print('all R2=%.3f '%(1-((ex-p)**2).sum()/((ex-ex.mean())**2).sum()),' '.join(f"{(['const']+nm)[c]}:{v:+.3f}" for c,v in zip(cols,b)))
