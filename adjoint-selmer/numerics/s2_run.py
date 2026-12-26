import sys, json, time
exec(open('/tmp/num/s1_deg.py').read().split('if __name__')[0])
exec(open('/tmp/num/s2_cong.py').read().replace("pari=cypari2.Pari(); pari.allocatemem(2*10**9)",""))
a,b=int(sys.argv[1]),int(sys.argv[2])
E,N,d=frey_best(a,b)
t=time.time(); N2,dim,r=congnum([int(x) for x in E[:5]])
print(json.dumps(dict(a=a,b=b,N=N,dim=dim,cong=r,tc=round(time.time()-t,1))),flush=True)
