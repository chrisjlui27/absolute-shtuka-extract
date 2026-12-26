import json, numpy as np, math
R=json.load(open('R.json'))
L2=math.log(2)
rows=[]
for r in R:
    base=(3*r['oo']+r['f2']-7)*L2
    rows.append([r['q'],r['logN'],r['logc'],base/r['logN'],r['ex']*L2/r['logN'],(r['ld']-r['l2'])/r['logN'],r['ld']/r['logN'],r['ex']])
A=np.array(rows)
print("quality bin | n | log deg/log N = base(2,rad) + excess(2) + odd part")
for lo,hi in [(0,.4),(.4,.5),(.5,.6),(.6,.7),(.7,.8),(.8,.9),(.9,1.0),(1.0,1.2),(1.2,2)]:
    s=(A[:,0]>=lo)&(A[:,0]<hi)
    if s.sum(): m=A[s].mean(0); print(f"[{lo},{hi}) {s.sum():5d} | {m[6]:.3f} = {m[3]:.3f} + {m[4]:.3f} + {m[5]:.3f}")
# regress excess (bits) on log N and quality
X=np.column_stack([np.ones(len(A)),A[:,1],A[:,0]])
b=np.linalg.lstsq(X,A[:,7],rcond=None)[0]; print("excess bits ~ %.2f + %.3f logN + %.3f quality"%tuple(b))
X=np.column_stack([np.ones(len(A)),A[:,1],A[:,0]])
b=np.linalg.lstsq(X,A[:,5]*A[:,1],rcond=None)[0]; print("odd log deg ~ %.2f + %.3f logN + %.3f quality"%tuple(b))
X=np.column_stack([np.ones(len(A)),A[:,1],A[:,2]])
b=np.linalg.lstsq(X,A[:,7]*L2,rcond=None)[0]; print("excess (nats) ~ %.2f + %.3f logN + %.3f log c"%tuple(b))
b=np.linalg.lstsq(X,A[:,5]*A[:,1],rcond=None)[0]; print("odd log deg ~ %.2f + %.3f logN + %.3f log c"%tuple(b))
