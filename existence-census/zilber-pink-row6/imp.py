import os,re,sys
ROOT=os.path.expanduser('~/src/abc-lean/src/')
def imports(mod):
    p=ROOT+mod.replace('.','/')+'.lean'
    if not os.path.exists(p): return None
    return re.findall(r'^import\s+(\S+)',open(p,encoding='utf8').read(),re.M)
def closure(mods):
    seen=set(); st=list(mods)
    while st:
        m=st.pop()
        if m in seen: continue
        im=imports(m)
        if im is None: continue
        seen.add(m); st.extend(im)
    return seen
if __name__=='__main__':
    tgt=sys.argv[1]; ex=sys.argv[2:]
    A=closure([tgt]); B=set().union(*[closure([e]) for e in ex]) if ex else set()
    for m in sorted(A-B): print(m)
