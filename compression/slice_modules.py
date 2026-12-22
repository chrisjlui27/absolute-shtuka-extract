#!/usr/bin/env python3
"""List the release modules needed for `dualNumber_3`, from the explorer's declaration graph.

Usage: python3 -I slice_modules.py <alpoge-anon-claude checkout> > modules.txt
Takes the declaration-level dependency closure of
`ArithmeticProofFramework.DyadicCycleBound.dualNumber_3` in
`explorer/data/views/AbcInequalityRationals/graph.json.gz`, the files holding those declarations, and
their import closure. Files are copied WHOLE (no declaration-level cutting), so the slice compiles
without the restore loop that declaration-level slicing needed.
"""
import gzip, json, sys
repo = sys.argv[1]
d = json.load(gzip.open(f'{repo}/explorer/data/views/AbcInequalityRationals/graph.json.gz'))
idx = {n: i for i, n in enumerate(d['name'])}
deps = [x[0::2] for x in d['deps']]
keep, st = set(), [idx['ArithmeticProofFramework.DyadicCycleBound.dualNumber_3']]
while st:
    x = st.pop()
    if x in keep: continue
    keep.add(x); st.extend(deps[x])
files = d['files']
mods, st = set(), list({d['file'][i] for i in keep})
while st:
    x = st.pop()
    if x in mods: continue
    mods.add(x); st.extend(files[x]['imports'])
print(f'# {len(keep)} declarations, {len(mods)} modules', file=sys.stderr)
for m in sorted(files[m]['path'] for m in mods): print(m)
