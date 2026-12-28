import numpy as np
from ward3d import *
print('griglia torta, n dispari e n,n,4n: max |Pi|/m_k su k minimi')
for n,t in ((5,10),(7,14),(9,18),(6,24),(8,32)):
  g=grids(n,t); r=[]
  for a in range(3):
    for m in ((0,0,0),(0,0,1),(1,0,0)):
      k=2*np.pi*(np.array(m)+CH[a]/2)/np.array([n,n,t]); mk=np.sqrt((abs(d(k))**2).sum())
      r.append(np.linalg.norm(pi_col(k,a,g),2)/mk)
  print(n,t,round(max(r),4),flush=True)
