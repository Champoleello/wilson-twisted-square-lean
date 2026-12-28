"""Tensore a due porte (segno di log Z) di Wilson SU(2) 3D + FP + Haar, dai vertici veri.
Vertici ricavati qui dal prodotto dei quattro esponenziali della plaquette; nessun codice altrui.
Generatori X_a=i sigma_a, S=sum_p (1-Tr/2), sezione d0* u=0, beta=1."""
import numpy as np, itertools as it, math
X=[1j*np.array(m,complex) for m in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
E=np.eye(3)
ad=np.zeros((3,3,3))            # [X_a,X_b]=ad[a][c,b] X_c
for a in range(3):
  for b in range(3):
    C=X[a]@X[b]-X[b]@X[a]
    for c in range(3): ad[a][c,b]=(-0.5*np.trace(X[c]@C)).real
planes=[(i,j,[(i,1,0*E[0]),(j,1,E[i]),(i,-1,E[j]),(j,-1,0*E[0])]) for i in range(3) for j in range(i+1,3)]
def coeff(N):
  """per ogni assegnazione gamba->fattore: tensore di colore della derivata mista N-esima di -Tr/2"""
  out={}
  for asg in it.product(range(4),repeat=N):
    T=np.zeros((3,)*N)
    for col in it.product(range(3),repeat=N):
      M=np.eye(2,dtype=complex)
      for r in range(4):
        L=[l for l in range(N) if asg[l]==r]
        if L:
          sg=(1 if r<2 else -1)**len(L)
          S=sum((np.linalg.multi_dot([X[col[l]] for l in p]) if len(p)>1 else X[col[p[0]]]) for p in it.permutations(L))
          M=M@(sg*S/math.factorial(len(L)))
      T[col]=(-0.5*np.trace(M)).real
    if abs(T).max()>1e-14: out[asg]=T
  return out
C3,C4=coeff(3),coeff(4)
def d(p): return np.exp(1j*p)-1
def prop(p):
  D=d(p); m2=(abs(D)**2).sum(-1)
  P=np.eye(3)-D[...,:,None]*D[...,None,:].conj()/m2[...,None,None]
  return P/m2[...,None,None],m2
def V3(k,p,q):   # indici [np, i,a, j,b, l,c]; p,q array
  R=np.zeros((len(p),3,3,3,3,3,3),complex)
  for i,j,F in planes:
    for asg,T in C3.items():
      ph=np.exp(1j*(k@F[asg[0]][2]+p@F[asg[1]][2]+q@F[asg[2]][2]))
      R[:,F[asg[0]][0],:,F[asg[1]][0],:,F[asg[2]][0],:]+=ph[:,None,None,None]*T
  return R
def pi_col(k,a,grid,classes=False):
  """blocco 3x3 (direzioni) per la porta di colore a, impulso k entrante e -k uscente.
  grid[c] = array degli impulsi della linea interna di colore c"""
  V=len(grid[0]); out={n:np.zeros((3,3),complex) for n in('W4','W3','FP2','FP1','H')}
  out['H']=-2/3*np.eye(3)+0j
  k=np.asarray(k,float)
  for c in range(3):
    p=grid[c]; G,m2=prop(p)
    # contatto Wilson -1/2 Tr(G V4[k,-k,.,.])
    for i,j,F in planes:
      for asg,T in C4.items():
        t=T[a,a,c,c]
        if t==0: continue
        f=[F[r] for r in asg]
        ph=np.exp(1j*(k@(f[0][2]-f[1][2])+p@(f[2][2]-f[3][2])))
        out['W4'][f[1][0],f[0][0]]+=-0.5*t*(ph*G[:,f[3][0],f[2][0]].conj()).sum()/V
    # contatto FP: M2=(1/12) d0*(ad f ad g+ad g ad f)d0, per direzione locale
    A=(ad[a]@ad[a])[c,c]*2/12
    out['FP2']+=np.diag((abs(d(p))**2/m2[:,None]).sum(0)*A/V)
    # bolle: linea p colore c, linea q=p+k colore c'
    for c2 in range(3):
      if ad[a][c2,c]==0: continue
      q=p+k; Gq,m2q=prop(q)
      for s in range(0,V,4000):
        sl=slice(s,s+4000)
        v=V3(k,p[sl],-q[sl])[:,:,a,:,c,:,c2]          # entra k,p esce q
        out['W3']+=0.5*np.einsum('nixy,njuv,nxu,nyv->ji',v,v.conj(),G[sl],Gq[sl].conj(),optimize=True)/V
      # FP bolla: M1_i(k): phi_p -> d_i(q)^* ad[a] (1+e^{ip_i})/2 ; ritorno con -k
      up=d(q).conj()*(1+np.exp(1j*p))/2*ad[a][c2,c]
      dn=d(p).conj()*(1+np.exp(1j*q))/2*ad[a][c,c2]
      # fase del link: la porta esterna sta sul sito x
      out['FP1']+=-1*np.einsum('ni,nj,n->ji',up,dn,1/(m2*m2q))/V
  tot=sum(out.values())
  return (tot,out) if classes else tot
CH=np.array([[1,0,0],[0,1,0],[1,1,0]])
def grids(n,t=None,twist=True):
  t=t or n; L=np.array([n,n,t]); g=[]
  for c in range(3):
    m=np.stack(np.meshgrid(*[np.arange(l) for l in L],indexing='ij'),-1).reshape(-1,3)
    g.append(2*np.pi*(m+(CH[c]/2 if twist else np.array([.5,.5,.5])))/L)
  return g
