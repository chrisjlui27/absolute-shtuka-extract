import sys, json
sys.argv_saved=sys.argv[:]
exec(open('/tmp/num/s1_deg.py').read().split('if __name__')[0])
a,b=int(sys.argv_saved[1]),int(sys.argv_saved[2]); tag=sys.argv_saved[3]
r=analyse(a,b,tmax=40); r['set']=tag
print(json.dumps(r),flush=True)
