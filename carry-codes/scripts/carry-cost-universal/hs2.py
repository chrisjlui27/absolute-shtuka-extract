from hs import *
import random
from pg import planes, plane_dep
rng=random.Random(2)
P,d=fano(); Q,e=dsum(P,d,P,d); stats(randbasis(Q,e,rng),e,"F+F random basis")
for dd in [4,5]:
    dims=(dd,(1<<dd)-1,(1<<dd)-1)
    pls=planes(dd); deps=[plane_dep(W,dd,rng) for W in pls]
    for k in [1,2,3,6,12]:
        sel=rng.sample(range(len(pls)),k); S=[]
        for i in sel: S+=deps[i]
        R=cancel(S)
        stats(R,dims,f"PG({dd-1},2) {k} planes")
