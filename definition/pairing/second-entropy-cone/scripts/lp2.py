import json, numpy as np
from scipy.optimize import linprog
cons=json.load(open('framecons.json'))
var={'bb_r':0,'bm_q':1,'mm_31':2,'mm_4':3,'mm_211':4}
const={'bb_ind':0,'bm_fun':1,'bm_ind':0,'mm_22':1}
A=[];b=[];seen=set()
for lhs,rhs,t,yy in cons:
    H=1.0 if yy=='b' else 2.0
    row=np.zeros(5); c=0.0
    for tn in lhs:
        if tn in var: row[var[tn]]+=1
        elif tn=='same': c+=H
        else: c+=const[tn]
    if rhs is not None:
        if rhs in var: row[var[rhs]]-=1
        elif rhs=='same': c-=H
        else: c-=const[rhs]
    c-=t*H
    if not row.any():
        if c>1e-9: print('VIOL',lhs,rhs)
        continue
    key=tuple(np.round(row,6))+(round(c,6),)
    if key in seen: continue
    seen.add(key); A.append(row); b.append(-c)
A=np.array(A);b=np.array(b)
bounds=[(0.10418,0.18872),(0.31010,0.5),(0.90909,1.25),(2/3,1.0),(1.2,1.5)]
for k,nm in enumerate(['r','q','u','s','t']):
    c=np.zeros(5);c[k]=1
    print(nm,round(linprog(c,A_ub=A,b_ub=b,bounds=bounds).fun,5),round(-linprog(-c,A_ub=A,b_ub=b,bounds=bounds).fun,5))
for row,bb in zip(A,b):
    if row[4]!=0: print(row,'<=',round(bb,4))
np.save('A5.npy',A); np.save('b5.npy',b)
