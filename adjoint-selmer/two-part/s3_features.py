import json, cypari2, math
from multiprocessing import Pool
def v(n,p):
    k=0
    while n%p==0: n//=p; k+=1
    return k
def work(chunk):
    pari=cypari2.Pari()
    res=[]
    for C in chunk:
        E=pari.ellinit(pari(C['opt'])); N=C['N']
        gr=pari.ellglobalred(E); 
        fa=pari.factor(N); ps=[int(x) for x in fa[0]]; es=[int(x) for x in fa[1]]
        D=int(E[11])
        loc=[]
        for q,e in zip(ps,es):
            lr=pari.elllocalred(E,q)
            loc.append(dict(q=q,f=e,eps=int(pari.ellrootno(E,q)),ap=int(pari.ellap(E,q)),vD=v(abs(D),q),cq=int(lr[3]),kod=int(lr[1])))
        tor=[int(x) for x in pari.elltors(E)[1]]
        t2=sum(1 for x in tor if x%2==0)
        a,b=C['a'],C['b']; c=a+b
        d=C['deg']
        C.update(loc=loc,tors=tor,t2=t2,omega=len(ps),v2deg=v(d,2),v3deg=v(d,3),
                 logc=math.log(c),logN=math.log(N),logdeg=math.log(d),
                 radabc=None)
        res.append(C)
    return res
if __name__=='__main__':
    T=json.load(open('classes.json'))
    chunks=[T[i::64] for i in range(64)]
    with Pool(4) as p: out=[r for c in p.map(work,chunks) for r in c]
    json.dump(out,open('feat.json','w')); print(len(out))
