import re,sys,os
root=sys.argv[1]; start=sys.argv[2]
seen=set(); st=[start]
while st:
    m=st.pop()
    if m in seen: continue
    seen.add(m)
    p=os.path.join(root,m.replace('.','/')+'.lean')
    if not os.path.exists(p): continue
    for l in open(p):
        mm=re.match(r'\s*(?:public\s+)?import\s+(\S+)',l)
        if mm: st.append(mm.group(1))
for t in sys.argv[3:]:
    print(t, t in seen)
print(len(seen))
