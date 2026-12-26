import os,re,sys,collections
ROOT=os.path.expanduser('~/src/abc-lean/src')
def mod2path(m): return os.path.join(ROOT,*m.split('.'))+'.lean'
cache={}
def imports(m):
    if m in cache: return cache[m]
    p=mod2path(m); r=[]
    if os.path.exists(p):
        for line in open(p,encoding='utf-8'):
            mm=re.match(r'\s*(?:public\s+)?import\s+(.*)',line)
            if mm:
                for x in mm.group(1).split():
                    if os.path.exists(mod2path(x)): r.append(x)
    cache[m]=r; return r
def closure(m):
    seen=set(); st=[m]
    while st:
        x=st.pop()
        if x in seen: continue
        seen.add(x); st.extend(imports(x))
    return seen
if __name__=='__main__':
    thms=sorted(f[:-5] for f in os.listdir(ROOT+'/Theorems') if f.endswith('.lean'))
    keys={'Zeta.RH.Main':'New.Zeta.RiemannHypothesis.Main','Zeta.CS':'New.Zeta.CastelnuovoSeveri','Lib.LFunction(any)':'Lib.LFunction.','New.Zeta(any)':'New.Zeta.','Lib.Modular':'Lib.Modular.','Lib.Automorphic':'Lib.Automorphic.','Lib.Theta':'Lib.Theta.','Lib.ClassField':'Lib.ClassField.','WittVanishing':'New.WittVanishing.','Model':'New.Model.'}
    print('theorem,size,'+','.join(keys))
    for t in thms:
        c=closure('Theorems.'+t)
        row=[str(sum(1 for x in c if x==v or (v.endswith('.') and x.startswith(v)))) for v in keys.values()]
        print(t,len(c),*row,sep=',')
