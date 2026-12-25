import sys; sys.path.insert(0,'.')
from latin import search
N=8
Zm=[0,0,1,1,2,2,3,3]
cases={
 '211':(Zm,[0,0,1,1,2,3,2,3]),
 '22':(Zm,[0,1,0,1,2,3,2,3]),
 'carry':(Zm,[i//2 if False else ((i+1)%8)//2 for i in range(8)]),
 '31':(Zm,[0,0,1,2,2,3,3,1]),
 'bit_m_half':([0,0,1,1,0,1,0,1],Zm),   # bit contains pair01 , pair23 in other side, pairs 45,67 split
 'm_bit_half':(Zm,[0,0,1,1,0,1,0,1]),
 'bb_r':([0,0,0,0,1,1,1,1],[0,0,0,1,1,1,1,0]),
}
for k,(a,b) in cases.items():
    s=search(N,a,b); print(k,'FOUND' if s else 'none', flush=True)
