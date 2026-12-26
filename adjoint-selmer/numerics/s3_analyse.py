# Pass numerics, script 3: split log deg phi by prime type; level-lowering tests; congruence-number comparison.
import json, math, sys, collections
import cypari2; pari=cypari2.Pari()
exec(open('/tmp/num/s1_deg.py').read().split('if __name__')[0].replace('pari.allocatemem(2*10**9); pari.default("parisizemax", 4*10**9)','pass'))
recs={}
for l in open('/tmp/num/deg.jsonl'):
    r=json.loads(l); recs[(r['a'],r['b'])]=r
cong={}
try:
    for l in open('/tmp/num/cong.jsonl'):
        r=json.loads(l); cong[(r['a'],r['b'])]=r
except FileNotFoundError: pass
weil={}
try:
    for l in open('/tmp/num/weil.jsonl'):
        w=json.loads(l); weil[(w['a'],w['b'])]=w
except FileNotFoundError: pass
nweil=0; frey_opt=collections.Counter()
for k,r in recs.items():
    w=weil.get(k)
    if w and w['degopt']:
        nweil+=1; frey_opt['frey=optimal' if w['frey_index']==w['weil'] else 'frey not optimal']+=1
        if w['degopt']!=r['deg']:
            r['deg']=w['degopt']; r['degfac']={str(int(p)):int(e) for p,e in zip(*[list(x) for x in pari.factor(w['degopt'])])} if w['degopt']>1 else {}
            r['degopt']=w['degopt']
L=math.log
rows=[]; ll=collections.Counter(); conv=collections.Counter(); irred=collections.Counter()
unexpl=[]
for k,r in sorted(recs.items(),key=lambda kv:kv[1]['N']):
    if r['degopt'] is None: continue   # only optimal-curve degrees
    N=r['N']; deg=r['deg']; Nf={int(p):e for p,e in r['Nfac'].items()}; D={int(p):e for p,e in r['vDelta'].items()}
    gf={int(p):e for p,e in r['degfac'].items()}
    part=dict(two=0,three=0,badN=0,good=0,goodLL=0)
    for l_,e in gf.items():
        w=e*L(l_)
        if l_==2: part['two']+=w
        elif l_==3: part['three']+=w
        elif l_ in Nf: part['badN']+=w
        else:
            part['good']+=w
            if any(Nf[p]==1 and D.get(p,0)%l_==0 for p in Nf): part['goodLL']+=w
    E,_,_=frey_best(r['a'],r['b'])
    for l_ in gf:
        if l_<5: continue
        llw=[p for p in Nf if Nf[p]==1 and D.get(p,0)%l_==0]
        tag=('LL' if llw else '')+('|N' if l_ in Nf else '')
        if not tag: tag='none'
        ll[tag]+=1
        red=len(pari.ellisomat(E,l_,1)[0])>1
        irred['red' if red else 'irr']+=1
        if tag=='none': unexpl.append((r['a'],r['b'],N,l_,gf[l_]))
    # converse: p||N, l>=5 prime, l | v_p(Delta) -> l | deg ?
    for p,e in Nf.items():
        if e!=1: continue
        v=D[p]
        for l_ in [int(x) for x in pari.factor(v)[0]] if v>1 else []:
            if l_>=5:
                conv['hit' if l_ in gf else 'miss']+=1
                if l_ not in gf: print('converse miss',r['a'],r['b'],'p',p,'l',l_,'v',v)
    ld=L(deg) if deg>1 else 0.0
    q=r['q']; s=r['set']
    c=cong.get(k)
    rows.append(dict(a=r['a'],b=r['b'],set=s,q=q,N=N,v2N=Nf.get(2,0),deg=deg,ld=ld,lN=L(N),part=part,cong=c['cong'] if c else None,omega=len(Nf),gf=gf))
out=[]
P=lambda *x: out.append(' '.join(str(y) for y in x))
P("## per-curve table: shares of log deg (optimal curve)")
P("a b | set | q | N | v2(N) | logdeg/logN | 2:/logN | 3:/logN | l>=5,l|N:/logN | l>=5,l∤N:/logN | deg factored")
for x in rows:
    p=x['part']; lN=x['lN']
    fac='·'.join(f"{l}^{e}" if e>1 else f"{l}" for l,e in sorted(x['gf'].items())) or '1'
    P(f"{x['a']} {x['b']} | {x['set']} | {x['q']:.3f} | {x['N']} | {x['v2N']} | {x['ld']/lN:.3f} | {p['two']/lN:.3f} | {p['three']/lN:.3f} | {p['badN']/lN:.3f} | {p['good']/lN:.3f} | {fac}")
def agg(sel,name):
    T=sum(x['ld'] for x in sel)
    if T==0: return
    s={k:sum(x['part'][k] for x in sel)/T for k in ['two','three','badN','good','goodLL']}
    P(f"{name}: n={len(sel)} | sum logdeg={T:.1f} | share 2={s['two']:.3f} | 3={s['three']:.3f} | l>=5,l|N={s['badN']:.3f} | l>=5,l∤N={s['good']:.3f} (of which LL {s['goodLL']:.3f}) | mean logdeg/logN={sum(x['ld']/x['lN'] for x in sel)/len(sel):.3f}")
P("\n## optimal curve: ellweilcurve used for",nweil,"curves;",dict(frey_opt))
P("\n## aggregate shares of sum log deg (goodLL = part of l>=5,l∤N explained by l | v_p(Delta), p||N)")
agg(rows,"all")
agg([x for x in rows if x['q']>=1.2],"q>=1.2")
agg([x for x in rows if x['q']<1],"q<1")
agg([x for x in rows if x['v2N']<=1],"semistable at 2 (v2N<=1)")
agg([x for x in rows if x['v2N']>1],"additive at 2")
agg([x for x in rows if x['N']>=5000],"N>=5000")
P("\n## largest l>=5, l∤N part (as power of N)")
for x in sorted(rows,key=lambda x:-x['part']['good']/x['lN'])[:8]:
    P(x['a'],x['b'],x['N'],f"{x['part']['good']/x['lN']:.3f}",x['gf'])
P("\n## l>=5 dividing deg: explanation counts (LL = l | v_p(Delta) for some p||N; |N = l divides N)")
P(dict(ll)); P("residual reducibility for those l:",dict(irred))
P("unexplained (a,b,N,l,exp):",unexpl)
P("\n## converse: p||N, l>=5, l | v_p(Delta) => l | deg ?",dict(conv))
# v2(deg) vs omega(N)
P("\n## v_2(deg) vs omega(N) and log N")
import statistics
xs=[(x['omega'],x['gf'].get(2,0),x['lN'],x['v2N']) for x in rows]
for om in sorted(set(o for o,_,_,_ in xs)):
    v=[t[1] for t in xs if t[0]==om]
    P(f"omega={om}: n={len(v)} v2(deg) mean={statistics.mean(v):.2f} min={min(v)} max={max(v)}")
# least squares v2*log2 ~ alpha*logN
num=sum(x['part']['two']*x['lN'] for x in rows); den=sum(x['lN']**2 for x in rows)
P(f"LSQ through 0: log(2-part) ≈ {num/den:.3f}·log N")
for key in ['three','badN','good','goodLL']:
    num=sum(x['part'][key]*x['lN'] for x in rows); P(f"LSQ: log({key}-part) ≈ {num/den:.3f}·log N")
num=sum(x['ld']*x['lN'] for x in rows); P(f"LSQ: log deg ≈ {num/den:.3f}·log N")
P("\n## congruence number vs deg (ARS: equal l-parts for l^2 ∤ N)")
P("a b | N | dim | deg | cong | cong/deg | l with l^2|N")
for x in rows:
    if x['cong'] is None: continue
    ratio=x['cong']//x['deg'] if x['cong']%x['deg']==0 else f"NOT MULTIPLE {x['cong']}/{x['deg']}"
    Nf=pari.factor(x['N']); sq=[int(Nf[0][i]) for i in range(len(Nf[0])) if int(Nf[1][i])>1]
    rf=pari.factor(ratio) if isinstance(ratio,int) and ratio>1 else None
    bad=[]
    if rf is not None:
        bad=[int(rf[0][i]) for i in range(len(rf[0])) if int(rf[0][i]) not in sq]
    P(f"{x['a']} {x['b']} | {x['N']} | | {x['deg']} | {x['cong']} | {ratio} | {sq} {'ARS VIOLATION '+str(bad) if bad else ''}")
print('\n'.join(out))
# --- dependence on quality q: per-logN parts, binned
print("\n## parts per log N, binned by quality q")
bins=[(0,0.6),(0.6,0.9),(0.9,1.2),(1.2,1.4),(1.4,2)]
for lo,hi in bins:
    sel=[x for x in rows if lo<=x['q']<hi and x['N']>=100]
    if not sel: continue
    m=lambda k: sum(x['part'][k]/x['lN'] for x in sel)/len(sel)
    print(f"q in [{lo},{hi}): n={len(sel)} | logdeg/logN={sum(x['ld']/x['lN'] for x in sel)/len(sel):.3f} | 2:{m('two'):.3f} 3:{m('three'):.3f} l|N:{m('badN'):.3f} l∤N:{m('good'):.3f} (LL {m('goodLL'):.3f}, unexplained {m('good')-m('goodLL'):.3f})")
# frequency of unexplained generic part
sel=[x for x in rows if x['N']>=100]
une=[ (x['part']['good']-x['part']['goodLL'])/x['lN'] for x in sel]
nz=[u for u in une if u>1e-9]
print(f"\ncurves N>=100: {len(sel)}; with unexplained l>=5,l∤N part: {len(nz)}; its size as power of N: median {sorted(nz)[len(nz)//2]:.3f}, max {max(nz):.3f}")
import statistics
# v2(deg) linear fit on omega
xs=[(x['omega'],x['gf'].get(2,0)) for x in rows]
mo=statistics.mean(o for o,_ in xs); mv=statistics.mean(v for _,v in xs)
sl=sum((o-mo)*(v-mv) for o,v in xs)/sum((o-mo)**2 for o,_ in xs)
print(f"v2(deg) ≈ {sl:.2f}·omega(N) + {mv-sl*mo:.2f}  (n={len(xs)})")
# --- level-lowering explanation for l=3 and for l>=5, l|N ; 2-part vs ramification
print("\n## LL test for l=3 and l|N (l>=5): l | deg vs exists p||N, p != l, with l | v_p(Delta)")
cnt=collections.Counter()
for k,r in recs.items():
    if r['degopt'] is None or r['N']<100: continue
    Nf={int(p):e for p,e in r['Nfac'].items()}; D={int(p):e for p,e in r['vDelta'].items()}
    gf={int(p):e for p,e in r['degfac'].items()}
    ll3=any(Nf[p]==1 and p!=3 and D[p]%3==0 for p in Nf)
    cnt[('3|deg' if 3 in gf else '3∤deg', 'LL3' if ll3 else 'noLL3')]+=1
    for l_ in Nf:
        if l_>=5:
            llx=any(Nf[p]==1 and D[p]%l_==0 for p in Nf)
            cnt[(f'l|N:{"l|deg" if l_ in gf else "l∤deg"}', 'LL' if llx else 'noLL')]+=1
for k_,v in sorted(cnt.items()): print(k_,v)
