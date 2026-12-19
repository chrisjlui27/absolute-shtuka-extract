import re,json,os,sys,gzip
log,src=sys.argv[1],sys.argv[2]
FORBID={'P/GaussianGeometryExistence/','P/Framework/DyadicCycleBound/'}
d=json.load(gzip.open(os.path.expanduser('~/src/alpoge-anon-claude/explorer/data/views/AbcInequalityRationals/graph.json.gz')))
bad={d['files'][d['file'][i]]['path'] for i,n in enumerate(d['name']) if n in ('Arithmetic.G.nonempty_binaryGaussianModel','ArithmeticProofFramework.nonempty_arithmeticGaussianGeometry_of_binaryModel')}
r=set(json.load(open(os.path.expanduser('~/work/restore.json'))))
files=set(m.group(1) for m in re.finditer(r'error: (?:\S*?/shtuka-abc/)?src/(\S+)\.lean:\d+',open(log,encoding='utf8').read()))
add=set()
for f in files:
    p=os.path.join(src,f+'.lean')
    for l in open(p,encoding='utf8'):
        m=re.match(r'^-- removed \(existence chain\): .*import (?:all )?(\S+)',l)
        if m: add.add(m.group(1).replace('.','/'))
names=d['name']; fpath=lambda i: d['files'][d['file'][i]]['path']
LOGT=open(log,encoding='utf8').read()
cands=[m.group(1).lstrip('@') for m in re.finditer(r"Unknown (?:identifier|constant) `([^`]+)`",LOGT)]
cands+=['.'.join(m.group(1).split('.')[-2:]) for m in re.finditer(r"does not contain `([^`]+)`",LOGT)]
cands+=[m.group(1).split('.')[-1] for m in re.finditer(r"does not contain `([^`]+)`",LOGT)]
for x in cands:
    hits=[i for i,n in enumerate(names) if n==x or n.endswith('.'+x)]
    if len(hits)>3: hits=[]   # ambiguous short name: skip
    for i in hits:
        mod=fpath(i)
        if not os.path.exists(os.path.join(src,mod+'.lean')): add.add(mod)
blocked=add&bad
add-=bad
new=add-r
json.dump(sorted(r|add),open(os.path.expanduser('~/work/restore.json'),'w'),indent=0)
print('error files',len(files),'restored now',len(new),sorted(new)[:8],'BLOCKED' if blocked else '',sorted(blocked))
if not new: print('NOPROGRESS')
