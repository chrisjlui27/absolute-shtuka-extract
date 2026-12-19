import re,os
p=os.path.expanduser('~/work/shtuka-abc/src/P/AbcPolynomialMethod/TowerConstants/UniformPrimeVanishingOfLiftingInputs.lean')
s=open(p,encoding='utf8').read()
s=re.sub(r'theorem abcStatementExplicitRelativeAbc.*?(?=\nend Arithmetic)', '-- abcStatementExplicitRelativeAbc removed: relative abc, not part of rational abc, used maxIdentity_39 chain\n', s, flags=re.S)
open(p,'w',encoding='utf8').write(s)
p=os.path.expanduser('~/work/shtuka-abc/src/P/AbcPolynomialMethod/AbcOverRationals/RationalAbcTheorem.lean')
L=open(p,encoding='utf8').read().split('\n')
hdr=[l for l in L if l.startswith('import')]
open(p,'w',encoding='utf8').write('\n'.join(hdr)+'\n\n-- The release\'s rational abc assembly (abcInequalityRationals, logarithmicRadicalBound, explicitRelativeAbc,\n-- cardConditionArithmetic_2) all ran through the existence step maxIdentity_39 and are removed.\n-- The replacement is AbsoluteShtuka.AbcFromShtuka (abc from one geometry).\n')
