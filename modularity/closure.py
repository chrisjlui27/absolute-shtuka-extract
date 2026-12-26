import sys,re,os
root=sys.argv[1]; targets=sys.argv[2:]
imp=re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»]+)',re.M)
seen=set(); ext=set(); stack=list(targets)
while stack:
    m=stack.pop()
    if m in seen: continue
    p=os.path.join(root,*m.split('.'))+'.lean'
    if not os.path.exists(p):
        ext.add(m.split('.')[0]); continue
    seen.add(m)
    src=open(p,encoding='utf8').read()
    head=src.split('\nsection')[0][:20000]
    for x in imp.findall(src[:30000]):
        stack.append(x)
print(len(seen), sorted(ext), file=sys.stderr)
for s in sorted(seen): print(s)
