import json, numpy as np, collections
D=json.load(open('feat.json'))
def v2(n):
    k=0
    while n%2==0 and n: n//=2;k+=1
    return k
g=collections.defaultdict(list)
for C in D:
    f2=next((l['f'] for l in C['loc'] if l['q']==2),0)
    oo=sum(1 for l in C['loc'] if l['q']>2)
    g[(f2,oo)].append(C['v2deg'])
print("f2  odd-omega  n  min v2  mean  max")
for k in sorted(g): 
    a=np.array(g[k]); print(k, len(a), a.min(), round(a.mean(),2), a.max())
