import re,sys,html,urllib.parse,subprocess
q=sys.argv[1]; n=sys.argv[2] if len(sys.argv)>2 else '25'
url="https://arxiv.org/search/?query="+urllib.parse.quote_plus(q)+"&searchtype=all&order=-announced_date_first&size=50"
t=subprocess.run(["curl","-s","-m","40","-A","Mozilla/5.0 research-client",url],capture_output=True,text=True).stdout
items=t.split('<li class="arxiv-result">')[1:]
print("##",q,len(items))
for it in items[:int(n)]:
    a=re.search(r'arxiv.org/abs/([\d.]+)',it); ti=re.search(r'<p class="title is-5 mathjax">\s*(.*?)\s*</p>',it,re.S); d=re.search(r'Submitted</span>\s*(.*?);',it,re.S)
    print(a.group(1) if a else '?', '|', d.group(1).strip() if d else '?','|', html.unescape(re.sub('<.*?>','',ti.group(1))).strip()[:130] if ti else '?')
