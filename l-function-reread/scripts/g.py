import gzip,json,sys,collections,os
REPO=os.path.expanduser('~/src/alpoge-anon-claude')
def load(view='AbcInequalityRationals'):
    return json.load(gzip.open(f'{REPO}/explorer/data/views/{view}/graph.json.gz'))
class G:
    def __init__(s,view='AbcInequalityRationals'):
        d=s.d=load(view); s.names=d['name']; s.N=len(s.names)
        s.deps=[x[0::2] for x in d['deps']]; s.et=[x[1::2] for x in d['deps']]
        s.rev=[[] for _ in range(s.N)]
        for i,ds in enumerate(s.deps):
            for j in ds: s.rev[j].append(i)
        s.root=d['roots'][0]; s.files=d['files']
        s.cl=s.down([s.root])
    def path(s,i): return s.files[s.d['file'][i]]['path']
    def find(s,suf): return [i for i,n in enumerate(s.names) if n==suf or n.endswith('.'+suf)]
    def down(s,roots):
        seen=set(); st=list(roots)
        while st:
            x=st.pop()
            if x in seen: continue
            seen.add(x); st.extend(s.deps[x])
        return seen
    def up(s,roots):
        seen=set(); st=list(roots)
        while st:
            x=st.pop()
            if x in seen: continue
            seen.add(x); st.extend(s.rev[x])
        return seen
