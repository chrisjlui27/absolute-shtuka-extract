import numpy as np, json
quads=np.array(json.load(open('quads.json')))
tri=json.load(open('tri_types.json'))
names=['same','bb_ind','bb_r','bm_fun','bm_ind','bm_q','mm_211','mm_22','mm_31','mm_4']
A5=np.load('A5.npy'); b5=np.load('b5.npy')
ph=np.linspace(0,np.pi/2,121); A,Bs=np.cos(ph),np.sin(ph)
a=A[None,:,None]; b=Bs[None,:,None]; g=A[None,None,:]; d=Bs[None,None,:]
def cosv(r,q,u,s,t):
    return np.array([1,-0.5,1.5*r-0.5,0.5,-1.0,1.5*q-1,1.5*t-2,-0.5,1.5*u-2,1.5*s-2])
def ok(r,q,u,s,t):
    x=np.array([r,q,u,s,t])
    if np.any(A5@x>b5+1e-9): return 'lin'
    c=cosv(r,q,u,s,t)
    th=np.arccos(np.clip(c,-1,1))
    for T in tri:
        an=[th[names.index(k)] for k in T]
        for i in range(3):
            if an[i]>an[(i+1)%3]+an[(i+2)%3]+1e-9: return 'tri'
    cm=c[quads]
    for k in range(0,len(cm),800):
        cc=cm[k:k+800]
        ab,cd,ac,ad,bc,bd=[cc[:,j][:,None,None] for j in range(6)]
        L=a*g*ac+a*d*ad+b*g*bc+b*d*bd
        R=(a*a+b*b+2*a*b*ab)*(g*g+d*d+2*g*d*cd)
        if np.where(L>0,L*L-R,-1).max()>1e-10: return 'quad'
    return True
tests={'flat':(0.18872,0.5,1.25,1.0,1.5),
 'bottom1':(0.105,0.32,0.95,2/3,1.32),
 'bottom2':(0.12,0.33,1.0,2/3,1.35),
 'bottom_floors':(0.10418,0.3101,0.90909,2/3,1.3101),
 's1_q_low':(0.12,0.35,1.1,1.0,1.35),
 's1_q_mid':(0.15,0.42,1.2,1.0,1.42),
}
for k,v in tests.items(): print(k,v,ok(*v))
