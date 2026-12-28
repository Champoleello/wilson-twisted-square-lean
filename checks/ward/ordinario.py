import numpy as np
from ward3d import *
import ward3d
# toro ordinario, fondo nullo, modi interni p=0 e p+k=0 esclusi (nota 13); lato 2^..; e controllo negativo
_prop=ward3d.prop
def prop0(p):
  D=d(p); m2=(abs(D)**2).sum(-1); z=m2<1e-20; m2=np.where(z,1,m2)
  G=(np.eye(3)-D[...,:,None]*D[...,None,:].conj()/m2[...,None,None])/m2[...,None,None]
  G[z]=0; return G,np.where(z,1e300,m2)
ward3d.prop=prop0
def g0(n):
  m=np.stack(np.meshgrid(*[np.arange(n)]*3,indexing='ij'),-1).reshape(-1,3)
  return [2*np.pi*m/n]*3
for n in (6,8,12,16,24):
  r=[];neg=[]
  for m in ((0,0,1),(1,1,1),(1,2,0)):
    k=2*np.pi*np.array(m)/n; mk=np.sqrt((abs(d(k))**2).sum())
    T,cl=pi_col(k,0,g0(n),True); x=np.linalg.norm(T,2)
    r.append((x/mk,x/mk/(1+abs(np.log(mk))))); neg.append(min(np.linalg.norm(T-v,2)/mk for v in cl.values()))
  print(n,'max |Pi|/m, |Pi|/(m(1+|log m|)):',np.max(r,0).round(4),' togliendo una classe, minimo |.|/m:',round(neg[0],3),flush=True)
