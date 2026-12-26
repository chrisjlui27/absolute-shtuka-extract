import json, numpy as np, math, collections
D=json.load(open('feat.json'))
def v2(n):
    k=0
    while n%2==0 and n: n//=2;k+=1
    return k
rows=[]; viol=[]
for C in D:
    om=C['omega']; allplus=all(l['eps']==1 for l in C['loc'])
    L=om-C['t2']-(0 if allplus else 1)
    if C['v2deg']<L: viol.append(C)
    odd=[l for l in C['loc'] if l['q']>2]
    E2=sum(v2(l['q']-l['ap']) for l in odd if l['f']==1)
    Tam=sum(v2(l['cq']) for l in C['loc'])
    f2=next((l['f'] for l in C['loc'] if l['q']==2),0)
    q=C['logc']/math.log(np.prod([l['q'] for l in C['loc']]) if True else 1)
    rows.append([C['v2deg'],om,L,E2,Tam,f2,C['t2'],C['rank'],C['logc'],C['logN'],C['logdeg'],C['v3deg'],q])
R=np.array(rows,float)
print("n =",len(R),"  AL lower bound violations:",len(viol))
y=R[:,0]
print("share of log deg at 2 (sum):", (y*math.log(2)).sum()/R[:,10].sum())
for om in sorted(set(R[:,1])):
    s=R[:,1]==om
    print(f"omega={int(om)} n={s.sum():5d} v2 mean {y[s].mean():.2f} min {y[s].min():.0f} max {y[s].max():.0f}  minus AL bound: mean {(y-R[:,2])[s].mean():.2f}  E2 mean {R[s,3].mean():.2f} Tam mean {R[s,4].mean():.2f}")
names=['const','omega','E2=sum v2(q-a_q)','Tam=sum v2(c_q)','f2','t2','rank','log c','log N']
X=np.column_stack([np.ones(len(R)),R[:,1],R[:,3],R[:,4],R[:,5],R[:,6],R[:,7],R[:,8],R[:,9]])
for cols,title in [([0,1],'omega only'),([0,1,2,3,4,5,6],'rad-type'),([0,1,2,3,4,5,6,7,8],'rad-type + log c + log N'),([0,1,7],'omega + log c')]:
    beta,res,*_=np.linalg.lstsq(X[:,cols],y,rcond=None)
    pred=X[:,cols]@beta; r2=1-((y-pred)**2).sum()/((y-y.mean())**2).sum()
    print(title, ' R2=%.3f'%r2, ' '.join(f"{names[c]}:{b:+.3f}" for c,b in zip(cols,beta)))
json.dump(dict(rows=rows),open('rows.json','w'))
