# candidate fix rows: for each XY, the rows pi2(XY)⊗e_b for every cross block b
import numpy as np, sys
from d2gen import *
rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 0)
def XYvec(X,Y):
    # X in AA (7x7 array [s,s2]), Y in BB (7x7 [t,t2]) -> U⊗U: u=(s,t), u'=(s2,t2)
    M=np.einsum('ab,cd->acbd',X,Y).reshape(49,49)%2   # [(s,t),(s2,t2)]
    # coords: Binv applied to both sides
    C=(Binv.astype(int)@M@Binv.T.astype(int))%2   # coords x coords
    out=np.zeros(RD,np.uint8)
    out[:138]=C[:46,46:].reshape(138); out[138:276]=C[46:,:46].reshape(138); out[276:]=C[46:,46:].reshape(9)
    return out
def write(cands,fname):
    with open(fname,'w') as f:
        for rv in cands:
            nz=np.nonzero(rv)[0]
            for b in range(NB):
                f.write(' '.join(str(b*RD+k) for k in nz)+'\n')
if __name__=="__main__":
    c=int(sys.argv[1]); kind=sys.argv[2]
    cands=[]
    for t in range(c):
        if kind=='rand':
            X=rng.integers(0,2,(7,7)); Y=rng.integers(0,2,(7,7))
        cands.append(XYvec(X,Y))
    write(cands,f'cand_{kind}_{c}.txt')
