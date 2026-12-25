# (a) check v >= d/(q-1) on Y-basis support (d = i+j-l); (b) freeze threshold eps_c where f_Y leaves log theta_q
import numpy as np, math
from valued import ybasis_tensor, support_arrays, f_value, theta
for l,ks in [(2,[1,2,3,4]),(3,[1,2]),(5,[1,2]),(7,[1])]:
    for k in ks:
        q=l**k; T=ybasis_tensor(q); S,v=support_arrays(T,l,q)
        d=S[:,0]+S[:,1]-S[:,2]; ok=bool(np.all(v>=d/(q-1)-1e-12)); tight=int(np.sum(np.isclose(v,np.ceil(d/(q-1)))))
        th=theta(q); it=3000 if q<20 else 1200
        lo,hi=0.0,1.0
        for _ in range(14):
            mid=(lo+hi)/2
            if f_value(S,v,q,math.log(mid),iters=it)-th>2e-5: hi=mid
            else: lo=mid
        print(f"l={l} k={k} q={q}: v>=d/(q-1) on all {len(S)} entries: {ok} (attained at {tight}); freeze threshold eps_c ~ {lo:.3f}")
