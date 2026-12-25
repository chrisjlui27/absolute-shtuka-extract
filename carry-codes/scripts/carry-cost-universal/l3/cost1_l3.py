from l3 import *
import pickle
S=pickle.load(open(sys.argv[1],"rb")); d=(len(S[0][0]),len(S[0][1]),len(S[0][2])); D=int(np.prod(d))
G=tan(S,d); E=carryE(S)
# annihilator: left kernel of G^T ... compute basis of {phi: G phi = 0}
Rm,piv=ech(G)
free=[c for c in range(D) if c not in piv]
ann=[]
for f in free:
    v=np.zeros(D,np.int64); v[f]=1
    for i,c in enumerate(piv): v[c]=(-Rm[i,f])%l
    ann.append(v)
ann=np.array(ann); t=(ann@E)%l
print("terms",len(S),"codim",len(ann),"E-class nonzero",t.any())
Phi=ann.reshape(len(ann),*d)
found=0
for x in itertools.product(range(l),repeat=d[0]):
    x=np.array(x)
    if not x.any(): continue
    Px=np.einsum('lijk,i->ljk',Phi,x)%l
    for y in itertools.product(range(l),repeat=d[1]):
        y=np.array(y)
        if not y.any(): continue
        M=np.einsum('ljk,j->lk',Px,y)%l
        Aug=np.concatenate([M,t[:,None]],1); R,pv=ech(Aug)
        if d[2] in pv: continue
        found+=1
        if found==1: print("single-term fix exists: x",x,"y",y)
        break
    if found: break
print("cost<=1:",bool(found))
