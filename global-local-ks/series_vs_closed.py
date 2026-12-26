# Compare the q-expansion excellent lift mod l^2 with the closed form lambda^l (1 + l R/H) as power series.
import sys
from dwork_lift import lam_of_s, revert, powr, compose, mul, inv
from theta import Qpoly
for l in [int(x) for x in sys.argv[1:]]:
    D=4*l+10; M=l*l
    L=lam_of_s(D,M); S=revert(L,D,M); phi=compose(L,powr(S,l,D,M),D,M)
    R,H=Qpoly(l)
    g=mul(R+[0]*(D-len(R)),inv(H+[0]*(D-len(H)),D,l),D,l)        # R/H mod l
    closed=[0]*D; closed[l]=1
    for i in range(D-l): closed[l+i]=(closed[l+i]+l*g[i])%M
    print(l,"match to degree",D-1,":",phi==closed,flush=True)
