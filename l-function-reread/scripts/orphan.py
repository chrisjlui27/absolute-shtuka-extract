import sys; sys.path.insert(0,'.')
from lib import *
DIRS=['P/SzpiroConjecture/ModularParametrization','P/SzpiroConjecture/LSeriesBounds','P/SzpiroConjecture/NewformLevels','P/SzpiroConjecture/ManinConstantBounds','P/SzpiroConjecture/CanonicalHeightBounds','P/SzpiroConjecture/TamagawaNumbers','P/SzpiroConjecture/SzpiroFromAbc']
for v in VIEWS:
    g=G(v)
    c={d:0 for d in DIRS}
    for i in g.cl:
        p=g.path(i)
        for d in DIRS:
            if p.startswith(d): c[d]+=1
    if any(c.values()): print(v,{k.split('/')[-1]:n for k,n in c.items() if n})
