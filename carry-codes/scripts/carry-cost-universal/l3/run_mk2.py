from l3 import *
import pickle
name=sys.argv[1]; A={'AG23':AG23,'MK':AG23[:,1:]}[name]; maxw=int(sys.argv[2])
d=(A.shape[0],A.shape[1],A.shape[1])
pts=singular_points(A,maxw)
def f(u):
    x,y,z=u; v=sum(int(x@A[:,p])*int(y[p])*int(z[p]) for p in range(A.shape[1]))
    assert v%3==0; return (v//3)%3
fv=np.array([f(u) for u in pts])
print(name,"maxw",maxw,"points",len(pts),flush=True)
V=np.array([tens(u) for u in pts])
ns,_,_=nullspace(V)
bad=[k for k in ns if (k@fv)%3]
print("kernel dim",len(ns),"basis vectors with odd total:",len(bad),flush=True)
if bad:
    k=min(bad,key=lambda k:np.count_nonzero(k))
    S=[]
    for i in np.nonzero(k)[0]: S+=[pts[i]]*int(k[i])
    ob,Rm,piv,E=obstructed(S,d)
    print("explicit dependency terms",len(S),"carry obstructed:",ob,"codim",np.prod(d)-len(piv))
    pickle.dump(S,open(f"dep_{name}.pkl","wb"))
