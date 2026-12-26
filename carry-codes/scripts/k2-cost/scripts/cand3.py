import numpy as np, sys
from cand import *
def oh(v): return vec(v,7).astype(int)
x,y=1,1
base=[]
for i in range(46):
    a,b,_=P[i]
    base.append(('L',i,XYvec(np.outer(oh(a),oh(x)),np.outer(oh(b),oh(y)))))
    base.append(('R',i,XYvec(np.outer(oh(x),oh(a)),np.outer(oh(y),oh(b)))))
rng=np.random.default_rng(5)
drop1=[base[k][2] for k in range(92) if k!=17]
write(drop1,'cand_drop1.txt')
keep=rng.permutation(92)[:82]
write([base[k][2] for k in sorted(keep)],'cand_drop10.txt')
write([base[k][2] for k in range(92) if base[k][0]=='L'],'cand_Lonly.txt')
