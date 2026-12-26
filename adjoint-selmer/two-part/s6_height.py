import json, numpy as np, math, collections
D=json.load(open('feat.json'))
def v2(n):
    k=0
    while n%2==0 and n: n//=2;k+=1
    return k
def rad(n):
    r=1;p=2
    while p*p<=n:
        if n%p==0:
            r*=p
            while n%p==0:n//=p
        p+=1
    return r*(n if n>1 else 1)
R=[]
for C in D:
    a,b=C['a'],C['b'];c=a+b
    f2=next((l['f'] for l in C['loc'] if l['q']==2),0); oo=sum(1 for l in C['loc'] if l['q']>2)
    base=3*oo+f2-7
    E2=sum(v2(l['q']-l['ap']) for l in C['loc'] if l['q']>2 and l['f']==1)-oo  # extra beyond 1 per prime
    Tam=sum(v2(l['cq']) for l in C['loc'])
    q=math.log(c)/math.log(rad(a*b*c))
    l2=C['v2deg']*math.log(2); l3=C['v3deg']*math.log(3)
    R.append(dict(N=C['N'],ex=C['v2deg']-base,E2=E2,Tam=Tam,t2=C['t2'],rk=C['rank'],logc=math.log(c),q=q,logN=C['logN'],ld=C['logdeg'],l2=l2,l3=l3,oo=oo,f2=f2))
ex=np.array([r['ex'] for r in R]); 
print("excess e = v2 - (3*omega_odd + f2 - 7): min",ex.min(),"mean %.2f"%ex.mean(),"max",ex.max())
print("distribution:",sorted(collections.Counter(ex.tolist()).items()))
# excess vs quality bins
qs=np.array([r['q'] for r in R]); lc=np.array([r['logc'] for r in R])
for lo,hi in [(0,.3),(.3,.5),(.5,.7),(.7,.9),(.9,1.1),(1.1,2)]:
    s=(qs>=lo)&(qs<hi)
    if s.sum(): print(f"quality [{lo},{hi}) n={s.sum():5d} excess mean {ex[s].mean():.2f} max {ex[s].max()}  odd-part logdeg/logN {np.mean([(R[i]['ld']-R[i]['l2'])/R[i]['logN'] for i in np.where(s)[0]]):.3f}  logdeg/logN {np.mean([R[i]['ld']/R[i]['logN'] for i in np.where(s)[0]]):.3f}")
for lo,hi in [(0,5),(5,7),(7,8),(8,9),(9,10),(10,11),(11,40)]:
    s=(lc>=lo)&(lc<hi)
    if s.sum(): print(f"log c [{lo},{hi}) n={s.sum():5d} excess mean {ex[s].mean():.2f} max {ex[s].max()}")
# regression of excess
X=np.array([[1,r['E2'],r['Tam'],r['t2'],r['rk'],r['logc'],r['logN']] for r in R],float)
nm=['const','E2extra','Tam','t2','rank','log c','log N']
for cols in ([0,1,2,3,4],[0,1,2,3,4,5,6],[0,1,2,3,4,6]):
    bta=np.linalg.lstsq(X[:,cols],ex,rcond=None)[0]; p=X[:,cols]@bta
    print('R2=%.3f '%(1-((ex-p)**2).sum()/((ex-ex.mean())**2).sum()),' '.join(f"{nm[c]}:{v:+.3f}" for c,v in zip(cols,bta)))
# within-N fixed effects
g=collections.defaultdict(list)
for i,r in enumerate(R): g[r['N']].append(i)
xs=[];ys=[];zs=[]
for N,ii in g.items():
    if len(ii)<2: continue
    m=np.mean([R[i]['logc'] for i in ii]); my=np.mean([ex[i] for i in ii])
    mz=np.mean([R[i]['Tam'] for i in ii])
    for i in ii: xs.append(R[i]['logc']-m); ys.append(ex[i]-my); zs.append(R[i]['Tam']-mz)
xs,ys,zs=map(np.array,(xs,ys,zs))
print("within-N (same conductor, %d curves, %d conductors): slope of excess on log c = %.3f"%(len(xs),sum(1 for ii in g.values() if len(ii)>1),(xs@ys)/(xs@xs)))
A=np.column_stack([xs,zs]); print("  controlling Tam:",np.linalg.lstsq(A,ys,rcond=None)[0])
json.dump(R,open('R.json','w'))
