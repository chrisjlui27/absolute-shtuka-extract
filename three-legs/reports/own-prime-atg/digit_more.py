import math,sys
from bases import digit_basis,tensor_in_basis,arrays
from valued import cY
for l,k in [(3,3),(2,5),(5,2)]:
    q=l**k; T=tensor_in_basis(digit_basis(l,k),q); S,v=arrays(T,l)
    print(f"l={l} k={k} digit |supp|={len(S)} slope c={cY(S,v,q):.4f}"); sys.stdout.flush()
