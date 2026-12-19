import os,re,sys
root=sys.argv[1]
def deps(m):
    p=os.path.join(root,m.replace('.','/')+'.lean')
    if not os.path.exists(p): return None
    out=[]
    for line in open(p,encoding='utf8'):
        s=line.strip()
        mm=re.match(r'^(?:public\s+)?(?:meta\s+)?import\s+(\S+)',s)
        if mm: out.append(mm.group(1))
        elif s and not s.startswith(('module','--','/-','@[','public section','prelude')) and not mm and s.startswith(('open','namespace','noncomputable','set_option','section','universe','variable','theorem','def','structure','/-!')): break
    return out
def closure(starts):
    seen=set();st=list(starts);ext=set()
    while st:
        m=st.pop()
        if m in seen: continue
        d=deps(m)
        if d is None: ext.add(m.split('.')[0]); continue
        seen.add(m); st+=d
    return seen,ext
if __name__=='__main__':
    s,e=closure(sys.argv[2:])
    lines=sum(sum(1 for _ in open(os.path.join(root,m.replace('.','/')+'.lean'),encoding='utf8')) for m in s)
    print(len(s),'modules',lines,'lines; external roots',e)
    for m in sorted(s): print(m,file=sys.stderr)
