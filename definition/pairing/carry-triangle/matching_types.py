import itertools, collections
V=range(8)
def matchings(vs):
    if not vs: yield []; return
    a=vs[0]
    for i in range(1,len(vs)):
        b=vs[i]; rest=vs[1:i]+vs[i+1:]
        for m in matchings(rest): yield [(a,b)]+m
Ms=list(matchings(list(V)))
M0=[(0,1),(2,3),(4,5),(6,7)]
def ctype(A,B):
    adj=collections.defaultdict(list)
    for a,b in A: adj[a].append(b); adj[b].append(a)
    for a,b in B: adj[a].append(b); adj[b].append(a)
    seen=set(); t=[]
    for v in V:
        if v in seen: continue
        st=[v]; c=0
        while st:
            u=st.pop()
            if u in seen: continue
            seen.add(u); c+=1; st+=adj[u]
        t.append(c//2)
    return tuple(sorted(t,reverse=True))
print(len(Ms), collections.Counter(ctype(M0,M) for M in Ms))
