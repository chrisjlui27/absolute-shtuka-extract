import json, sys, cypari2
from multiprocessing import Pool
def work(chunk):
    pari=cypari2.Pari(); pari.allocatemem(10**9, silent=True) if False else None
    res=[]
    for a,b in chunk:
        best=None
        for d in (1,-1,2,-2):
            E=pari.ellinit([0,d*(b-a),0,-d*d*a*b,0]); E=pari.ellminimalmodel(E)
            N=int(pari.ellglobalred(E)[0])
            if best is None or N<best[0]: best=(N,[int(x) for x in E[0:5]],d)
        if best[0]<=499999: res.append((a,b)+best)
    return res
if __name__=='__main__':
    T=json.load(open('triples.json')); n=4
    chunks=[T[i::64] for i in range(64)]
    with Pool(n) as p: out=[r for c in p.map(work,chunks) for r in c]
    print(len(out)); json.dump(out,open('frey.json','w'))
