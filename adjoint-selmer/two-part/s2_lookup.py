import json, glob
F=json.load(open('frey.json'))
need={}
for a,b,N,ai,d in F: need.setdefault(N,[]).append((a,b,ai,d))
cls={}; rank={}
for f in sorted(glob.glob('/tmp/ec/allcurves.*')):
    for line in open(f):
        w=line.split(); N=int(w[0])
        if N in need: cls[(N,w[3])]=(w[1],int(w[2])); rank[(N,w[1])]=int(w[4])
deg={}
for f in sorted(glob.glob('/tmp/ec/degphi.*')):
    for line in open(f):
        w=line.split(); N=int(w[0])
        if N in need: deg[(N,w[1])]=(int(w[2]),int(w[3]),w[5])
out={}; miss=0; dup=0
for N,L in need.items():
    for a,b,ai,d in L:
        k=(N,'['+','.join(map(str,ai))+']')
        if k not in cls: miss+=1; continue
        c,num=cls[k]
        key=f"{N}{c}"
        if key in out: dup+=1; continue
        optnum,dg,optai=deg[(N,c)]
        out[key]=dict(a=a,b=b,N=N,cls=c,freynum=num,twist=d,optnum=optnum,deg=dg,opt=optai,rank=rank[(N,c)])
print(len(out),'classes; missing',miss,'dup triples',dup)
json.dump(list(out.values()),open('classes.json','w'))
