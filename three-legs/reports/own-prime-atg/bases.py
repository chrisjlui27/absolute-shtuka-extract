# More Z_l-bases for the own-prime addition tensor: digit (Witt-like) basis prod_j (g^{l^j}-1)^{a_j},
# plus random unipotent perturbations of the Y-basis (mod l^K); report f_B(eps) and slope c_B at eps=1.
import numpy as np, math, itertools, random, sys
from fractions import Fraction
from valued import vl, f_value, cY, ybasis_tensor, theta
import sympy as sp
def group_mult(q):
    # basis vectors as integer coefficient vectors in group basis g^0..g^{q-1}
    def mul(u,w):
        r=[0]*q
        for i,a in enumerate(u):
            if a:
                for j,b in enumerate(w):
                    if b: r[(i+j)%q]+=a*b
        return r
    return mul
def tensor_in_basis(Bcols,q):
    # Bcols: list of q integer vectors (group coords), unimodular over Z_l. structure constants via exact rational solve
    M=sp.Matrix(q,q,lambda r,c: Bcols[c][r]); Minv=M.inv()
    mul=group_mult(q); T={}
    for i in range(q):
        for j in range(q):
            prod=sp.Matrix(mul(Bcols[i],Bcols[j])); coords=Minv*prod
            for l in range(q):
                a=coords[l]
                if a!=0: T[(i,j,l)]=sp.Rational(a)
    return T
def vrat(a,l):
    a=sp.Rational(a); return vl(int(a.p),l)-vl(int(a.q),l)
def arrays(T,l):
    S=np.array(list(T.keys())); v=np.array([vrat(a,l) for a in T.values()],dtype=float); return S,v
def poly_to_group(coeffs,q):  # polynomial in g -> group vector (mod g^q-1)
    r=[0]*q
    for e,a in enumerate(coeffs): r[e%q]+=a
    return r
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def digit_basis(l,k):
    q=l**k; cols=[]
    for n in range(q):
        digs=[(n//l**j)%l for j in range(k)]; poly=[1]
        for j,a in enumerate(digs):
            f=[-1]+[0]*(l**j-1)+[1]   # g^{l^j}-1
            for _ in range(a): poly=pmul(poly,f)
        cols.append(poly_to_group(poly,q))
    return cols
def y_basis(q):
    cols=[]
    for n in range(q):
        poly=[1]
        for _ in range(n): poly=pmul(poly,[-1,1])
        cols.append(poly_to_group(poly,q))
    return cols
if __name__=="__main__":
    for l,k in [(2,2),(2,3),(3,2),(2,4)]:
        q=l**k
        for name,B in [("Y",y_basis(q)),("digit",digit_basis(l,k))]:
            T=tensor_in_basis(B,q); S,v=arrays(T,l)
            c=cY(S,v,q); f=[f_value(S,v,q,math.log(e),iters=1500) for e in (0.5,0.8,0.9,0.95)]
            print(f"l={l} k={k} {name:5s} |supp|={len(S):4d} minv={v.min():.0f} slope c={c:.4f} f(.5,.8,.9,.95)={[round(x,4) for x in f]}  logθ={theta(q):.4f}")
        sys.stdout.flush()
    # random unipotent perturbations of Y basis (lower-triangular w.r.t. degree, integer entries in [-l^2,l^2])
    random.seed(1)
    for l,k,trials in [(2,2,300),(3,1,300),(2,3,60)]:
        q=l**k; Y=y_basis(q); best=(None,None)
        cs=[]
        for t in range(trials):
            cols=[]
            for n in range(q):
                col=list(Y[n])
                for m in range(n+1,q):
                    a=random.randint(-l*l,l*l)
                    if random.random()<0.5: col=[x+a*y for x,y in zip(col,Y[m])]
                cols.append(col)
            T=tensor_in_basis(cols,q); S,v=arrays(T,l)
            if v.min()<0: continue
            c=cY(S,v,q); f=f_value(S,v,q,math.log(0.9),iters=800)
            cs.append((c,f))
        cs=np.array(cs)
        print(f"random unipotent l={l} k={k}: n={len(cs)} slope max={cs[:,0].max():.4f} min={cs[:,0].min():.4f}; f(0.9) min={cs[:,1].min():.4f} (Y-basis c={cY(*arrays(tensor_in_basis(Y,q),l),q):.4f})")
