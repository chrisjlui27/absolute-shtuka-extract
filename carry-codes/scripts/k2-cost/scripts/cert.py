import json, numpy as np, itertools
from run_cost import carry, tangent_gens
from gf2 import Basis, annihilator, dot
T1=[tuple(t) for t in json.load(open('D1terms.json'))['terms']]
d=(7,7,46); D=7*7*46
B=Basis()
for g in tangent_gens(T1,d): B.add(g)
ann=annihilator(B,D); E=carry(T1,d)
tv=[dot(p,E) for p in ann]
# functional p: bit index (s*7+t)*46+j  -> phi_j in U* (49 bits) per column j
Phi=[]
for p in ann:
    cols=[]
    for j in range(46):
        v=0
        for u in range(49):
            if p>>(u*46+j)&1: v|=1<<u
        cols.append(v)
    Phi.append(cols)
hset=set(c for cols in Phi for c in cols if c)
print("distinct column functionals",len(hset))
# for each j, column functionals over all ann: should be in {0,h_j}
hj=[set(cols[j] for cols in Phi)-{0} for j in range(46)]
print("per-column distinct nonzero:",[len(s) for s in hj])
hj=[next(iter(s)) if s else 0 for s in hj]
classes={h:i for i,h in enumerate(sorted(set(hj)))}
cls=[classes[h] for h in hj]
print("classes per column",cls)
# J vectors
Jv=[sum(1<<j for j in range(46) if cols[j]) for cols in Phi]
# rank of h's within class subsets: search min rank certificate
hvec={h:h for h in set(hj)}
def rank_of(hs):
    b=Basis(); [b.add(h) for h in hs]; return len(b.pv)
# basis of N as J-space with E-values
best=None
allh=sorted(set(hj))
for r in (1,2,3):
    for S in itertools.combinations(allh,r):
        if rank_of(S)!=r: continue
        # span closure of S
        span=set([0])
        for h in S: span|={x^h for x in span}
        allowed=[j for j in range(46) if hj[j] in span]
        mask=sum(1<<j for j in allowed)
        # subspace of N with support in mask: solve: combos of Jv with support ⊆ mask
        # do elimination on (Jv restricted to complement) augmented with combo bits and E value
        rows=[(Jv[i] & ~mask, Jv[i], tv[i]) for i in range(len(Jv))]
        # find combination with outside=0 and tv=1
        piv={}
        found=False
        for (o,full,t) in rows:
            while o:
                h=o.bit_length()-1
                if h in piv: po,pf,pt=piv[h]; o^=po; full^=pf; t^=pt
                else: break
            if o: piv[o.bit_length()-1]=(o,full,t)
            elif t: found=full; break
        if found is not False:
            print("certificate of U|C rank",r,"classes",S,"support",bin(found).count('1'),[j for j in range(46) if found>>j&1]); best=r; break
    if best: break
json.dump({"hj":hj,"Jv":Jv,"tv":tv},open('cert.json','w'))
