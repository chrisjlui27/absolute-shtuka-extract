import gzip,json,sys,collections,os
d=json.load(gzip.open(sys.argv[1])); out=sys.argv[2]; ms=json.load(open(sys.argv[3])); dry=len(sys.argv)>4
names=d['name']; deps=d['deps']; idx={n:i for i,n in enumerate(names)}
def closure(root, cut=None):
    seen=set(); st=[root]
    while st:
        x=st.pop()
        if x in seen: continue
        seen.add(x); ds=deps[x][0::2]
        if cut and x in cut: ds=[y for y in ds if y not in cut[x]]
        st.extend(ds)
    return seen
root=d['roots'][0]; m39=idx['Arithmetic.AbcPolynomialMethod.maxIdentity_39']
ex={idx['Arithmetic.G.nonempty_binaryGaussianModel'],idx['ArithmeticProofFramework.nonempty_arithmeticGaussianGeometry_of_binaryModel']}
full=closure(root); cond=closure(root,{m39:ex})
up=set(idx[n] for n in ms['up'])
strip=up if __import__('os').environ.get('ONLYUP') else (full-cond)|up
files=d['files']; keep=set(ms['keep'])
byf=collections.defaultdict(list)
for i in strip:
    f=files[d['file'][i]]['path']
    if f in keep: byf[f].append(i)
print('files to strip',len(byf),'decls',sum(map(len,byf.values())))
for f,ids in sorted(byf.items()):
    p=os.path.join(out,f+'.lean'); L=open(p,encoding='utf8').read().split('\n')
    rng=sorted((d['l0'][i],d['l1'][i],names[i]) for i in ids)
    if dry:
        for a,b,n in rng[:2]: print(f,a,b,n,'|',L[a-1][:80])
        continue
    kill=set()
    for a,b,n in rng:
        k=a-2
        while k>=0:
            t=L[k].strip()
            if t.startswith('@[') : k-=1; continue
            if t.endswith('-/'):
                j=k
                while j>=0 and '/--' not in L[j]: j-=1
                if j>=0: k=j-1; continue
            break
        kill.update(range(k+1,b))
    # also drop attribute/doc lines immediately above (doc comments /-- ... -/) handled if within range
    L=[('' if k in kill else l) for k,l in enumerate(L)]
    L.insert(0,'') if False else None
    open(p,'w',encoding='utf8').write('\n'.join(L))
