exec(open('sup.py').read().split('best=9')[0])
rng=np.random.default_rng(7); res=[]
for t in range(120):
    k=(3,2,2); n=2+2+12
    r=minimize(viol,rng.normal(size=n)*3,args=(k,),method='Nelder-Mead',options={'maxiter':8000}); res.append((r.fun,r.x))
f,x=min(res,key=lambda z:z[0]); k=(3,2,2)
p1=np.exp(np.clip(x[:2],-30,30));p1/=p1.sum(); p2=np.exp(np.clip(x[2:4],-30,30));p2/=p2.sum()
W=np.exp(np.clip(x[4:],-30,30)).reshape(2,2,3); W/=W.sum(2,keepdims=True)
np.set_printoptions(precision=3,suppress=True); print(f,p1,p2); print(W)
