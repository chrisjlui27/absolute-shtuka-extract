import re,sys,html,subprocess,time
for a in sys.argv[1:]:
    t=subprocess.run(["curl","-s","-m","40","-A","Mozilla/5.0 research-client","https://arxiv.org/abs/"+a],capture_output=True,text=True).stdout
    ti=re.search(r'<h1 class="title mathjax"><span class="descriptor">Title:</span>(.*?)</h1>',t,re.S)
    au=re.search(r'<div class="authors">(.*?)</div>',t,re.S)
    ab=re.search(r'<blockquote class="abstract mathjax">(.*?)</blockquote>',t,re.S)
    sub=re.findall(r'<strong>\[v\d+\]</strong>.*?</a>\)?\s*(.*?)<',t,re.S)
    f=lambda s: html.unescape(re.sub(r'<.*?>','',s)).strip().replace('\n',' ') if s else '?'
    print('=== ',a,'|',f(ti.group(1) if ti else ''),'|',f(au.group(1) if au else '')[:150])
    print(f(ab.group(1) if ab else '')[:1500]); print()
    time.sleep(2)
