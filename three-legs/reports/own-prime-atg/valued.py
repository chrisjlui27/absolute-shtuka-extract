# Part 2: valued support functional f_B(eps) of the addition tensor of Z/l^k over Z_l
# in the Y-basis (Y = g-1) and the group basis; c_Y(k) = d f_Y / d log eps at eps=1 (LP).
import numpy as np, math, sys
from math import comb
from scipy.optimize import linprog
def vl(n,l):
    if n==0: return 10**9
    v=0
    while n%l==0: n//=l; v+=1
    return v
def ybasis_tensor(q):
    # reduce Y^n, n<2q-1, modulo f(Y)=(1+Y)^q-1 = Y^q + sum_{i=1}^{q-1} C(q,i) Y^i  (integers)
    red=[]
    for n in range(2*q-1):
        c=[0]*(n+1); c[n]=1
        for d in range(n,q-1,-1):
            a=c[d]
            if a:
                c[d]=0
                for i in range(1,q): c[d-q+i]-=a*comb(q,i)
        red.append(c[:q]+[0]*max(0,q-len(c)))
    T={}
    for i in range(q):
        for j in range(q):
            for l,a in enumerate(red[i+j][:q]):
                if a: T[(i,j,l)]=a
    return T
def support_arrays(T,l,q):
    S=np.array(list(T.keys())); v=np.array([vl(a,l) for a in T.values()],dtype=float)
    return S,v
def f_value(S,v,q,logeps,iters=4000):
    n=len(S); P=np.ones(n)/n; eta=0.5
    best=-1e9
    for it in range(iters):
        g=np.zeros(n); val=0.0
        for k in range(3):
            m=np.bincount(S[:,k],weights=P,minlength=q); mm=np.where(m>0,m,1)
            val+=-(m[m>0]*np.log(m[m>0])).sum()/3
            g+=(-np.log(mm[S[:,k]])-1)/3
        val+=logeps*(P*v).sum(); g+=logeps*v
        best=max(best,val)
        P=P*np.exp(eta*(g-g.max())); P/=P.sum()
    return best
def cY(S,v,q):
    n=len(S); A=[];b=[]
    for k in range(3):
        for a in range(q-1):  # last row redundant
            A.append((S[:,k]==a).astype(float)); b.append(1.0/q)
    A.append(np.ones(n)); b.append(1.0)
    r=linprog(v,A_eq=np.array(A),b_eq=np.array(b),bounds=(0,None),method='highs')
    return r.fun if r.status==0 else None
def theta(q):
    xs=np.linspace(1e-4,1,20001)
    return min(math.log(sum(x**i for i in range(q)))-(q-1)/3*math.log(x) for x in xs[::10])
if __name__=="__main__":
    for l,ks in [(2,[1,2,3,4]),(3,[1,2,3]),(5,[1,2]),(7,[1])]:
        for k in ks:
            q=l**k; T=ybasis_tensor(q); S,v=support_arrays(T,l,q)
            vals={int(x):int((v==x).sum()) for x in np.unique(v)}
            c=cY(S,v,q)
            print(f"l={l} k={k} q={q} |supp|={len(S)} valuation counts={vals} c_Y={c:.4f}  c_Y/k={c/k:.4f}")
            line=[]
            for eps in [0.0,0.1,0.3,0.5,0.7,0.9,0.99,1.0]:
                le=math.log(eps) if eps>0 else -60
                line.append(f"{eps}:{f_value(S,v,q,le, iters=1500 if q<30 else 600):.4f}")
            print("   f_Y(eps) =",", ".join(line),f"| log theta_q={theta(q):.4f} log q={math.log(q):.4f}")
            sys.stdout.flush()
