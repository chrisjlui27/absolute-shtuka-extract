import json,os,re,shutil,sys
src,out,ms=sys.argv[1],sys.argv[2],json.load(open(sys.argv[3]))
for m in ms['keep']:
    p=os.path.join(out,m+'.lean'); os.makedirs(os.path.dirname(p),exist_ok=True)
    txt=open(os.path.join(src,m+'.lean'),encoding='utf8').read()
    if m in ms['edits']:
        e=ms['edits'][m]; lines=txt.split('\n'); new=[]; added=False
        for l in lines:
            mm=re.match(r'^\s*((?:public\s+)?(?:meta\s+)?)import\s+(?:all\s+)?(\S+)',l)
            if mm and mm.group(2).replace('.','/') in e['remove']:
                if not added:
                    pre=mm.group(1)
                    new.append(f"{pre}import Mathlib  -- was reached through a removed existence module")
                    for a in e['add']:
                        if a!=m: new.append(f"{pre}import {a.replace('/','.')}  -- re-routed around existence module")
                    added=True
                new.append('-- removed (existence chain): '+l.strip()); continue
            new.append(l)
        txt='\n'.join(new)
    open(p,'w',encoding='utf8').write(txt)
print('wrote',len(ms['keep']))
