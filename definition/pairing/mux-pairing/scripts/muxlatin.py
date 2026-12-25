import sys, itertools, signal
from latin import search
# combos (m, c0, c1)
combos={'A':(0,0,0),'B':(1,0,1),'C':(0,1,0),'D':(1,1,0),'E':(0,1,1),'F':(1,1,1)}
def typeclass(counts):
    ms=[]
    for k,c in counts.items(): ms+= [k]*c
    G=sorted(set(itertools.permutations(ms)))
    return G
def run(counts):
    G=typeclass(counts)
    Zl=[tuple(combos[x][0] for x in g) for g in G]
    Zpl=[tuple(combos[x][1:] for x in g) for g in G]
    canon=lambda L:[ {v:i for i,v in enumerate(dict.fromkeys(L))}[v] for v in L]
    PZ=canon(Zl); PZp=canon(Zpl)
    import math
    from collections import Counter
    H=lambda P:-sum(c/len(P)*math.log2(c/len(P)) for c in Counter(P).values())
    print(counts,'|G|=',len(G),'H(Z)=%.3f H(Z\')=%.3f I=%.3f'%(H(PZ),H(PZp),H(PZ)+H(PZp)-math.log2(len(G))),flush=True)
    s=search(len(G),PZ,PZp)
    print('  table:', 'FOUND' if s else 'none',flush=True)
    return s
signal.alarm(int(sys.argv[1]) if len(sys.argv)>1 else 600)
run({'A':1,'B':1,'C':1,'D':1})
run({'A':1,'B':1,'C':1,'F':1})
run({'A':1,'C':1,'D':1})
run({'A':1,'B':1,'D':1})
