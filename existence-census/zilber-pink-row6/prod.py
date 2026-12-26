import sys,re,collections
sys.path.insert(0,'/mnt/project-files/research/track36-shtuka-extraction')
from g import G,REPO
g=G('ZilberPinkConjecture'); d=g.d
SRC=f'{REPO}/projects/15-zilber-pink/src/'
A=g.find('GaloisActionOnPoints.appendGt')[0]
print('consumers of appendGt:',[g.names[i] for i in g.rev[A]])
# who calls canonInProof / BaseBaseIsAlgebraicYData
for nm in ['IsPreconnectedConnectedComponentInTheory.canonInProof']:
    i=g.find(nm)[0]; print(nm,'used by',[g.names[j] for j in g.rev[i]][:20])
P=[i for i in g.find('submoduleMatrixLie')+g.find('lieSubringLie_2') if 'LieBoth' in g.path(i)]
cl=g.down(P)
print('producer closure',len(cl), 'of', len(g.cl))
agg=[i for i in cl if 'nonempty_arithmeticGaussianGeometry' in g.names[i] or g.names[i].endswith('ArithmeticGaussianGeometry')]
print('AGG in producer closure:',[g.names[i] for i in agg][:10])
# shared with Abc / RH closures?
import json
others={}
for v in ['AbcInequalityRationals','RiemannHypothesis']:
    try:
        h=G(v); others[v]=set(h.names[i] for i in h.cl)
    except Exception as e: print(v,e)
names_cl=set(g.names[i] for i in cl)
for v,s in others.items(): print(v,'shared decls',len(names_cl&s))
only=[i for i in cl if all(g.names[i] not in s for s in others.values())]
print('producer-only decls',len(only))
c=collections.Counter('/'.join(g.path(i).split('/')[1:3]) for i in only)
for k,n in c.most_common(40): print(n,k)
import pickle; pickle.dump(dict(only=only,cl=list(cl)),open('prod.pkl','wb'))
