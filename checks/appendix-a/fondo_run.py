import sys,os,time;sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fondo import *
mode,L=sys.argv[1],int(sys.argv[2])
e=np.array([1,2,2])/3.
al=np.array([.70,-.55,.40])*np.pi
c=np.outer(al,e)/L; rng=np.random.default_rng(3); B=rng.normal(size=(3,3));B-=np.outer(B@e,e);B*=0.3/np.linalg.norm(B)/L
O=np.zeros((3,3))
if mode=='Pi':
  ks=[(0,0,1),(1,0,0),(1,1,0),(1,2,-1)]
  for nm,cc,zz in (('0',O,O),('c',c,c),('c+B',c,c+B)):
    r,_=run(L,cc,zz,ks); o=[]
    for k,T in r:
      m=np.linalg.norm(np.exp(2j*np.pi*np.array(k)/L)-1);o.append(round(np.linalg.norm(T,2)/m,3))
    print(L,nm,'|Pi|/m_k',o,'hermit.',f'{max(abs(T-T.conj().T).max() for _,T in r):.1e}',flush=True)
else:
  ks=[k for k in it.product(range(L),repeat=3) if any(k)]
  w=[run(L,cc,zz,ks,True)[1] for cc,zz in ((O,O),(c,c),(c,c+B))]
  print('W',L,[round(x,5) for x in w],'(W-W0)/L',round((w[1]-w[0])/L,4),round((w[2]-w[0])/L,4),'W0/V',round(w[0]/L**3,5),flush=True)
