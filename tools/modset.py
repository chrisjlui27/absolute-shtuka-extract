import gzip,json,sys,collections,os,re
d=json.load(gzip.open(sys.argv[1])); src=sys.argv[2]
names=d['name']; deps=d['deps']; idx={n:i for i,n in enumerate(names)}
N=len(names)
def closure(root, cut=None):
    seen=set(); st=[root]
    while st:
        x=st.pop()
        if x in seen: continue
        seen.add(x); ds=deps[x][0::2]
        if cut and x in cut: ds=[y for y in ds if y not in cut[x]]
        st.extend(ds)
    return seen
root=d['roots'][0]
m39=idx['Arithmetic.AbcPolynomialMethod.maxIdentity_39']
ex={idx['Arithmetic.G.nonempty_binaryGaussianModel'],idx['ArithmeticProofFramework.nonempty_arithmeticGaussianGeometry_of_binaryModel']}
full=closure(root); cond=closure(root,{m39:ex})
# reverse deps of m39 within full
rev=collections.defaultdict(set)
for x in full:
    for y in deps[x][0::2]: rev[y].add(x)
up=set();st=[m39]
while st:
    x=st.pop()
    if x in up: continue
    up.add(x); st+=list(rev[x])
files=d['files']; fp=lambda i: files[d['file'][i]]['path']
print('decls using maxIdentity_39:',[(names[i],fp(i)) for i in up])
condF=set(fp(i) for i in cond); fullF=set(fp(i) for i in full)
existF=fullF-condF
import re as _re
NOTA=_re.compile(r"^\s*(@\[[^\]]*\]\s*)?(scoped |local )?(notation|infix|infixl|infixr|prefix|postfix|macro|syntax|macro_rules|elab|declare_syntax_cat|register_|initialize)")
allF=set(files[x]['path'] for x in range(len(files)))
deadF=set()
for f in allF-condF:
    p=os.path.join(src,f+'.lean')
    if not os.path.exists(p) or f.startswith('Statements'): continue
    if any(NOTA.match(l) for l in open(p,encoding='utf8')): continue
    deadF.add(f)
print('dead/existence files without notation (dropped too)',len(deadF-existF))
existF=existF|deadF
import json as _j
restore=set(_j.load(open(os.path.expanduser('~/work/restore.json')))) if os.path.exists(os.path.expanduser('~/work/restore.json')) else set()
existF=existF-restore
print('restored',len(restore))
print('existence-only files',len(existF))
def imps(m):
    out=[]
    for line in open(os.path.join(src,m+'.lean'),encoding='utf8'):
        mm=re.match(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)',line)
        if mm and not mm.group(1).startswith(('Mathlib','Batteries','Aesop','Qq','Lean','Std','Plausible','ProofWidgets','ImportGraph','LeanSearchClient','Init')): out.append(mm.group(1).replace('.','/'))
    return out
start=['Statements/AbcInequalityRationals']+[fp(i) for i in up]
keep=set();st=list(start)
while st:
    m=st.pop()
    if m in keep or m in existF: continue
    keep.add(m); st+=imps(m)
# frontier replacement for removed edges
def pub_imps(m):
    p=os.path.join(src,m+'.lean'); txt=open(p,encoding='utf8').read()
    ismod=any(l.strip()=='module' for l in txt.split('\n')[:3])
    out=[]
    for line in txt.split('\n'):
        mm=re.match(r'^\s*(public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)',line)
        if mm and mm.group(2).split('.')[0] in ('P','Q','Statements') and (mm.group(1) or not ismod): out.append(mm.group(2).replace('.','/'))
    return out
def exist_frontier(e):
    seen=set();st=[e];fr=set()
    while st:
        m=st.pop()
        if m in seen: continue
        seen.add(m)
        for g in pub_imps(m):
            if g in existF: st.append(g)
            else: fr.add(g)
    return fr
edits={}
while True:
    extra=set()
    for m in list(keep):
        rm=[g for g in imps(m) if g in existF]
        if rm:
            fr=set().union(*[exist_frontier(e) for e in rm])
            edits[m]={'remove':rm,'add':sorted(fr)}
            extra|=fr
    new=[m for m in extra if m not in keep and m not in existF]
    if not new: break
    st=list(new)
    while st:
        m=st.pop()
        if m in keep or m in existF: continue
        keep.add(m); st+=imps(m)
lines=sum(sum(1 for _ in open(os.path.join(src,m+'.lean'),encoding='utf8')) for m in keep)
print('kept modules',len(keep),'lines',lines,'edited',len(edits))
print('kept non-cond (no-decl-in-view) modules',len(keep-condF))
allexist_lines=sum(sum(1 for _ in open(os.path.join(src,m+'.lean'),encoding='utf8')) for m in existF)
print('dropped existence files',len(existF),'lines',allexist_lines)
json.dump({'keep':sorted(keep),'edits':edits,'up':[names[i] for i in up],'upfiles':sorted(set(fp(i) for i in up))},open(sys.argv[3],'w'),indent=1)
