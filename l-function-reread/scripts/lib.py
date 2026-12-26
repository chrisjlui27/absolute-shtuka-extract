import sys,os,gzip,json,re,collections,glob
sys.path.insert(0,'.')
from g import G,REPO
VIEWS=[v['id'] for v in json.load(open(f'{REPO}/explorer/data/views.json'))]
VPROJ={v['id']:v['project'] for v in json.load(open(f'{REPO}/explorer/data/views.json'))}
PDIRS={}
for p in sorted(os.listdir(f'{REPO}/projects')):
    PDIRS[p[:2]]=f'{REPO}/projects/{p}/src'
def projdir(data):
    # data like 'project-02~X', 'project-zeros', 'project-zilber-pink'
    k=data.split('~')[0].replace('project-','')
    k={'zeros':'14','zilber-pink':'15'}.get(k,k)
    return PDIRS[k]
_ext={}
def ext(data):
    if data not in _ext: _ext[data]=json.load(gzip.open(f'{REPO}/explorer/data/{data}/ext.json.gz'))
    return _ext[data]
_src={}
def srclines(pd,path):
    k=(pd,path)
    if k not in _src:
        try: _src[k]=open(f'{pd}/{path}.lean',encoding='utf-8').read().split('\n')
        except Exception as e: _src[k]=None
    return _src[k]
class V(G):
    def __init__(s,view):
        super().__init__(view); d=s.d; s.view=view
        s.pd=projdir(d['data']); s.E=ext(d['data']); s.kinds=d['kinds']
    def kind(s,i): return s.kinds[s.d['kind'][i]]
    def text(s,i):
        L=srclines(s.pd,s.path(i))
        if L is None: return ''
        return '\n'.join(L[s.d['l0'][i]-1:s.d['l1'][i]])
    def sig(s,i):
        L=srclines(s.pd,s.path(i))
        if L is None: return ''
        d=s.d; a=d['kw'][i]-1; b=d['bl'][i]-1
        ls=L[a:b+1]
        if not ls: return ''
        ls[-1]=ls[-1][:d['bc'][i]]
        return '\n'.join(ls)
    def loc(s,i): return f"{s.path(i)}.lean:{s.d['l0'][i]}"
    def extrefs(s,i): return [s.E['names'][x] for x in s.E['refs'][s.d['pidx'][i]]]
    def reach_avoid(s,avoid):
        seen=set(); st=[s.root]
        while st:
            x=st.pop()
            if x in seen or x in avoid: continue
            seen.add(x); st.extend(s.deps[x])
        return seen
