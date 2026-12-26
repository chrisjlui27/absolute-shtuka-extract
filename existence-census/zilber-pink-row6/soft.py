import sys,re,collections,pickle
sys.path.insert(0,'/mnt/project-files/research/track36-shtuka-extraction')
from g import G,REPO
g=G('ZilberPinkConjecture'); d=g.d
SRC=f'{REPO}/projects/15-zilber-pink/src/'
only=pickle.load(open('prod.pkl','rb'))['only']
pats={'ultra':r'Ultrafilter|hyperfilter|ultrafilter','zorn':r'zorn|Zorn','hb':r'exists_extension_norm|exists_extension_of_le|exists_dual_vector|geometric_hahn_banach|hahn_banach','baire':r'Baire|dense_iInter_of|dense_sInter_of|dense_biInter_of|BaireSpace','cpt':r'iInter_nonempty|isCompact_univ_pi|isCompact_pi_infinite|elim_finite_subcover|elim_finite_subfamily|exists_clusterPt|ultrafilter_le_nhds|tendsto_subseq|IsCompact\.|CompactSpace|isCompact_iff','tilt':r'PreTilt|Perfection','iso':r'ringEquiv_of_equiv_of_charZero|ringEquivOfCardinalEqOfCharEq|IsAlgClosed\.lift|IsAlgClosed\.k','choice':r'Classical\.choice|Classical\.choose|\.some\b|choose_spec|Exists\.choose','germ':r'Germ|Filter\.Germ','agg':r'ArithmeticGaussianGeometry'}
cache={}
out=collections.defaultdict(list)
for i in only:
    f=g.path(i)
    if f not in cache:
        try: cache[f]=open(SRC+f+'.lean',encoding='utf8').read().split('\n')
        except: cache[f]=None
    L=cache[f]
    if L is None: continue
    a,b=d['l0'][i],d['l1'][i]
    seg=L[a-1:b]
    for k,p in pats.items():
        rx=re.compile(p)
        hl=[a+j for j,l in enumerate(seg) if rx.search(l)]
        if hl: out[k].append((g.names[i],f,hl))
for k in pats:
    print('###',k,len(out[k]))
    for n,f,hl in out[k][:40]: print('  ',n,f,hl[:4])
