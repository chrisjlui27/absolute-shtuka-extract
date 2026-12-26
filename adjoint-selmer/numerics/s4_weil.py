# Pass numerics, script 4: identify the strong Weil (optimal) curve via ellweilcurve Smith invariants [1,1]
import sys, json, time
exec(open('/tmp/num/s1_deg.py').read().split('if __name__')[0])
a,b=int(sys.argv[1]),int(sys.argv[2])
E,N,d=frey_best(a,b)
t=time.time(); W=pari.ellweilcurve(E)
idx=[i for i in range(len(W[1])) if str(W[1][i])=='[1, 1]']
degs=[str(pari.ellmoddegree(pari.ellinit(c))) for c in W[0]]
own=[i for i in range(len(W[0])) if list(W[0][i][:5])==list(E[:5])]
print(json.dumps(dict(a=a,b=b,N=N,smith=str(W[1]),degs=degs,weil=idx,frey_index=own,degopt=int(degs[idx[0]]) if idx else None,t=round(time.time()-t,1))),flush=True)
