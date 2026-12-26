import re,collections,json,sys
sys.path.insert(0,'.')
from lib import *
# Mathlib constant patterns (analytic number theory / L-functions)
PAT={
 'riemannZeta':r'^riemannZeta|completedRiemannZeta|RiemannHypothesis',
 'dedekindZeta':r'dedekindZeta',
 'LSeries':r'^LSeries|^DirichletCharacter\.LFunction|LFunction',
 'DirichletChar':r'^DirichletCharacter',
 'vonMangoldt':r'vonMangoldt',
 'chebyshev':r'Chebyshev|chebyshev|primeCounting|Nat\.Primes.*summable|Nat\.Prime.*tendsto',
 'mellin/fourier':r'mellin|Mellin|fourierIntegral|FourierTransform|Real\.fourier',
 'modularForm':r'^ModularForm|^CuspForm|EisensteinSeries|ModularGroup|UpperHalfPlane|jacobiTheta|ModularFormClass',
 'complexAnalysis':r'Differentiable.*ℂ|DifferentiableOn ℂ|AnalyticAt|AnalyticOn|Complex\.cpow|cauchyPowerSeries|circleIntegral|hasSum_taylorSeries',
 'Gamma':r'Complex\.Gamma|Real\.Gamma|Gammaℝ|Gammaℂ',
}
PROJPAT={'artinL':r'artinLSeries|ArtinL','RH_proj':r'[Rr]iemannHypothesis','EulerFactor':r'EulerFactor','Frobenius':r'[Ff]robenius'}
out={}
for v in VIEWS:
    g=V(v)
    cnt=collections.Counter(); ex=collections.defaultdict(set)
    for i in g.cl:
        refs=g.extrefs(i)
        for k,p in PAT.items():
            hits=[r for r in refs if re.search(p,r)]
            if hits: cnt[k]+=1; ex[k].update(hits[:3])
        for k,p in PROJPAT.items():
            if re.search(p,g.names[i]): cnt[k]+=1; ex[k].add(g.names[i])
    out[v]={'closure':len(g.cl),'cnt':dict(cnt),'ex':{k:sorted(s)[:8] for k,s in ex.items()}}
    print(v,len(g.cl),dict(cnt),flush=True)
json.dump(out,open('./scan-out.json','w'),indent=1)
