import sys,re,collections
sys.path.insert(0,'/mnt/project-files/research/track36-shtuka-extraction')
from g import G,REPO
g=G('ZilberPinkConjecture'); d=g.d
print('root',g.names[g.root],'closure',len(g.cl))
for nm in ['GaloisActionOnPoints.appendGt','GaloisActionOnPoints.powIdentitySubringCondition','IsPreconnectedConnectedComponentInTheory.idealCondition_22','LieBoth.submoduleMatrixLie','submoduleMatrixLie','lieSubringLie_2']:
    ids=g.find(nm); print(nm,[(g.names[i],g.path(i)) for i in ids][:3])
import pickle; pickle.dump(None,open('/dev/null','wb'))
