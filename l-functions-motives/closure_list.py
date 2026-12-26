import sys,re,os
src=sys.argv[1]
seen=set(); st=list(sys.argv[2:])
while st:
    m=st.pop()
    if m in seen: continue
    seen.add(m)
    p=os.path.join(src,*m.split('.'))+'.lean'
    if not os.path.exists(p): continue
    for line in open(p):
        mm=re.match(r'\s*(?:public\s+)?import\s+(\S+)',line)
        if mm and not mm.group(1).startswith('Mathlib'): st.append(mm.group(1))
for m in sorted(seen):
    if os.path.exists(os.path.join(src,*m.split('.'))+'.lean'): print(m)
