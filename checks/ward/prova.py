import numpy as np, time
from ward3d import *
rng=np.random.default_rng(1)
def hesslog(p,h=1e-4):
  f=lambda q: np.log((abs(d(q))**2).sum())
  I=np.eye(3); return np.array([[(f(p+h*(I[i]+I[j]))-f(p+h*(I[i]-I[j]))-f(p-h*(I[i]-I[j]))+f(p-h*(I[i]+I[j])))/(4*h*h) for j in range(3)] for i in range(3)])
print('A) k=0, identita punto per punto: tensore = -4 Hess log D, tre colori')
e=0
for _ in range(20):
  p=rng.uniform(.4,5.8,3)
  for a in range(3):
    T,cl=pi_col(np.zeros(3),a,[np.array([p])]*3,True)
    # simmetrizzo p,-p
    T2=pi_col(np.zeros(3),a,[np.array([-p])]*3)
    e=max(e,abs((T+T2)/2+4*hesslog(p)).max())
print('   scarto massimo',e)
print('B) media su griglia torta a k=0 (non e un modo ammesso) e classi separate')
for n in (8,16,32,48):
  T,cl=pi_col(np.zeros(3),0,grids(n),True)
  print(n,'|tot|*n=%.4f'%(np.linalg.norm(T,2)*n),{k:round(v[0,0].real,4) for k,v in cl.items()})
print('C) k ammesso minimo e altri, reticolo n,n,2n: |Pi|/m_k e |Pi|/(m_k(1+|log m_k|))')
for n in (6,8,12,16,24):
  g=grids(n,2*n); r=[]
  for a in range(3):
    for m in ((0,0,0),(0,0,1),(1,0,0),(1,1,1),(2,1,3)):
      k=2*np.pi*(np.array(m)+CH[a]/2)/np.array([n,n,2*n])
      T=pi_col(k,a,g); mk=np.sqrt((abs(d(k))**2).sum())
      # trasversalita non imposta; norma piena
      x=np.linalg.norm(T,2); r.append((x/mk,x/mk/(1+abs(np.log(mk))),x))
  r=np.array(r); print(n,'max',r.max(0).round(4))
