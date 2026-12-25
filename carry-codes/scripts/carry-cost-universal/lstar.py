# L* test for flattenings of a dependency P (list of (x,y,z) bitmasks), pairing factors (f1,f2)
from gf2 import Basis
from search1 import mat
from wlift import solve
def lstar_test(pairs,a,b,verbose=True):
    B=Basis(); basis=[]
    piv={}
    for (y,z) in pairs:
        m=mat(y,z,b); v,mk=m,0
        while v:
            h=v.bit_length()-1
            if h in piv: v^=piv[h][0]; mk^=piv[h][1]
            else: break
        if v:
            i=len(basis); basis.append((y,z)); mk^=1<<i
            piv[v.bit_length()-1]=(v,mk)
    def express(m):
        v,mk=m,0
        while v:
            h=v.bit_length()-1; v^=piv[h][0]; mk^=piv[h][1]
        return mk
    U=[]
    for (y,z) in set(pairs):
        mk=express(mat(y,z,b))
        if bin(mk).count('1')>1: U.append((mk,(y,z)))
    ok=solve(basis,U,a,b)
    if verbose: print(f"  {a}x{b} dimW={len(basis)} others={len(U)} liftable={ok}")
    return ok,basis,U
if __name__=="__main__":
    from configs import fano
    P,d=fano()
    print("flatten (B,C):"); lstar_test([(y,z) for x,y,z in P],7,7)
    print("flatten (A,B):"); lstar_test([(x,y) for x,y,z in P],3,7)
    print("flatten (A,C):"); lstar_test([(x,z) for x,y,z in P],3,7)
