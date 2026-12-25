import random, gl
random.seed(2)
# control: perturb o by a non-bilinear function -> should fail often
orig=gl.conditions
def cond_bad(P,n,m,r):
    rows=orig(P,n,m,r); return [(row, rhs ^ (hash((row,))%2 if random.random()<0.3 else 0)) for row,rhs in rows]
cnt=0;tot=0;nz=0
for t in range(200):
    r,n,m=random.choice([(3,3,3),(3,4,4)])
    P=gl.randP(r,n,m,.5)
    rows=orig(P,n,m,r); nz+=len(rows)
    tot+=1
    if gl.solve(cond_bad(P,n,m,r),r*n*m) is None: cnt+=1
print("control fails",cnt,"/",tot,"avg rows",nz/tot)
