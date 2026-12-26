import numpy as np
rng=np.random.default_rng(5)
N=4_000_000
a,b,c=rng.random((3,N))*rng.choice([1,10],size=(3,N))+1e-9
J1=np.maximum(a,b)+rng.random(N)*np.minimum(a,b)
J2=np.maximum(b,c)+rng.random(N)*np.minimum(b,c)
J3=J1+J2-b
f=lambda x,J: np.arccos(np.sqrt(np.clip(x/J,0,1)))
L=f(a,J3)+f(c,J3); R=f(a,J1)+f(b,J1)+f(b,J2)+f(c,J2)
v=L-R; i=np.argmax(v); print('max viol deg',np.degrees(v[i]), a[i],b[i],c[i],J1[i],J2[i])
