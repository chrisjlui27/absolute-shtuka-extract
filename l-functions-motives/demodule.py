import sys,os,re
S,O,lst=sys.argv[1:4]
n=0
for f in open(lst).read().split():
    dst=os.path.join(O,f)
    if os.path.exists(dst): continue
    s=open(os.path.join(S,f),encoding='utf8').read().split('\n')
    out=[]
    for l in s:
        if l.strip()=='module': continue
        l=re.sub(r'^public import ','import ',l)
        l=re.sub(r'^@\[expose\] public section','section',l)
        l=re.sub(r'^public section','section',l)
        l=re.sub(r'^public (theorem|def|lemma|abbrev|instance|structure|noncomputable)',r'\1',l)
        out.append(l)
    os.makedirs(os.path.dirname(dst),exist_ok=True)
    open(dst,'w',encoding='utf8').write('\n'.join(out)); n+=1
print('copied',n)
