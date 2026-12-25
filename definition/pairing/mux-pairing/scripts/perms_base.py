from itertools import permutations, product
O=range(8)
def ker(f): return tuple(tuple(f[a]==f[b] for b in O) for a in O)
c0=[e%2 for e in O]; c1=[e//2%2 for e in O]; c2=[e//4 for e in O]
mux=[c1[e] if c0[e]==0 else c2[e] for e in O]
sel=[(c0[e],c1[e]) for e in O]
c0mux=[(c0[e],mux[e]) for e in O]
top=[e//2 for e in O]; topp=[((e+1)%8)//2 for e in O]
bit2=[e//4 for e in O]; bit1=[e//2%2 for e in O]; xr=[(bit1[e]+bit2[e])%2 for e in O]
P=list(permutations(O))
def iso(k,kp,l,lp):
    for s in P:
        if ker([k[s[a]] for a in O])==ker(l) and ker([kp[s[a]] for a in O])==ker(lp): return s
    return None
#print('E2 (top\',bit2)~(sel,mux)', iso(topp,bit2,sel,mux))
#print('E3 (top\',xr)~(sel,mux)', iso(topp,xr,sel,mux))
