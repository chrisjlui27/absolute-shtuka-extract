import numpy as np
from math import acos,sqrt,degrees
HA,HB,HAB=1.0,2.0,2.5
def a(lo,hi): return acos(min(1,sqrt(lo/hi)))
best=(9,None)
for x in np.linspace(0,1.5,301):
  for y in np.linspace(0,0.5,101):
    h1=HA+min(x,HAB-HA); h2=HB+min(y,HAB-HB)
    c=min(x+y,HAB,x+HA,y+HB)
    if c<=0: continue
    L=a(HA,h1)+a(c,h1)+a(c,h2)+a(HB,h2)
    if L<best[0]: best=(L,x,y)
L=best[0];print(degrees(L),best[1:],'q>=',np.cos(L)*sqrt(HA*HB))
