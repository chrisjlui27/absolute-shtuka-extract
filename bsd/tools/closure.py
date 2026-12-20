import os,re,sys,collections,json
root=sys.argv[1]; start=sys.argv[2]
imp=re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»\-]+)',re.M)
def path(m): return os.path.join(root,*m.split('.'))+'.lean'
seen={}; ext=collections.Counter(); stack=[start]
while stack:
    m=stack.pop()
    if m in seen: continue
    p=path(m)
    if not os.path.exists(p): ext[m.split('.')[0]]+=1; seen[m]=None; continue
    src=open(p,encoding='utf-8').read()
    # imports only in header: stop at first non-import, non-comment line is hard; take all import lines
    deps=imp.findall(src)
    seen[m]=(deps,src.count('\n'))
    stack+=deps
loc={m:v for m,v in seen.items() if v}
print('local modules',len(loc),'lines',sum(v[1] for v in loc.values()))
print('external roots',dict(ext))
tops=collections.Counter('.'.join(m.split('.')[:3]) for m in loc)
lin=collections.Counter()
for m,v in loc.items(): lin['.'.join(m.split('.')[:3])]+=v[1]
for k,c in tops.most_common(): print(f'{k:50s} {c:6d} {lin[k]:9d}')
json.dump({m:v[0] for m,v in loc.items()},open(sys.argv[3],'w'))
