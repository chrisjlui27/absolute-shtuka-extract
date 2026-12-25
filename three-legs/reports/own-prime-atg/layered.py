# Formulation (L): layered pushforward, release-sInfLog style, in the Y-basis:
#   L_Y(eps) = log sum_m eps^m * exp(zeta_Y(T_m)), T_m = entries of valuation m (unvalued support functional)
# vs formulation (V): valued support functional f_Y(eps). Both are upper bounds for their own inf over bases/lifts.
import numpy as np, math
from valued import ybasis_tensor, support_arrays, f_value, theta
for l,k in [(2,1),(2,2),(3,1),(2,3),(3,2)]:
    q=l**k; T=ybasis_tensor(q); S,v=support_arrays(T,l,q)
    layers={}
    for m in np.unique(v):
        idx=v==m; layers[int(m)]=f_value(S[idx],np.zeros(idx.sum()),q,0.0,iters=1500)
    row=[]
    for eps in [0.0,0.25,0.5,0.75,1.0]:
        Lv=math.log(sum((eps**m if m>0 else 1.0)*math.exp(z) for m,z in layers.items()))
        Vv=f_value(S,v,q,math.log(eps) if eps>0 else -60,iters=1500)
        row.append(f"eps={eps}: L={Lv:.3f} V={Vv:.3f}")
    print(f"l={l} k={k} logθ={theta(q):.3f} logq={math.log(q):.3f} | "+" ; ".join(row))
