"""Pi(k) e W con fondo costante (c,z) non nullo, z=c+B non commutante. Tutto dai vertici veri."""
import numpy as np, itertools as it, sys, math
X=[1j*np.array(m,complex) for m in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
ad=np.zeros((3,3,3))
for a in range(3):
  for b in range(3):
    C=X[a]@X[b]-X[b]@X[a]
    for c in range(3): ad[a][c,b]=(-0.5*np.trace(X[c]@C)).real
E=np.eye(3)
planes=[(i,j,[(i,1,0*E[0]),(j,1,E[i]),(i,-1,E[j]),(j,-1,0*E[0])]) for i in range(3) for j in range(i+1,3)]
def series(f,A):           # f lista di coefficienti
  R=np.zeros_like(A);P=np.eye(len(A),dtype=A.dtype)
  for x in f: R=R+x*P;P=P@A
  return R
EXP=[1/math.factorial(k) for k in range(30)]
from fractions import Fraction
def bern(n):
  B=[Fraction(1)]
  for m in range(1,n):
    B.append(-sum(math.comb(m+1,k)*B[k] for k in range(m))/(m+1))
  return B
B_=bern(30); F2=[float(B_[k]/math.factorial(k)) for k in range(30)]    # X/(e^X-1)
F1=[x*(-1)**k for k,x in enumerate(F2)]                                 # X/(1-e^-X)
def deriv(coef,Z,dirs):    # derivata multilineare esatta con nilpotenti
  m=len(dirs);n=len(Z);D=2**m
  A=np.kron(np.eye(D),Z).astype(complex)
  for l,Xl in enumerate(dirs):
    N=np.zeros((D,D))
    for s in range(D):
      if not s>>l&1: N[s|1<<l,s]=1
    A=A+np.kron(N,Xl)
  R=series(coef,A); return R[(D-1)*n:D*n,0:n]
def lie(z): return sum(z[a]*X[a] for a in range(3))
def adj(z): return sum(z[a]*ad[a] for a in range(3)).astype(complex)
def setup(z):
  # D^m exp(eps(z_i+.)) per direzione, segno, m<=4
  T={}
  for i in range(3):
    for sg in (1,-1):
      for m in range(5):
        A=np.zeros((3,)*m+(2,2),complex)
        for col in it.product(range(3),repeat=m):
          if tuple(sorted(col))!=col: continue
          M=deriv(EXP,sg*lie(z[i]),[sg*X[c] for c in col])
          for pc in set(it.permutations(col)): A[pc]=M
        T[i,sg,m]=A
  def vert(N):
    out=[]
    for i,j,F in planes:
      for asg in it.product(range(4),repeat=N):
        legs=[[l for l in range(N) if asg[l]==r] for r in range(4)]
        s='';ops=[]
        let='abcd';mats='xyzwx'
        for r in range(4):
          s+=(',' if r else '')+''.join(let[l] for l in legs[r])+mats[r]+mats[r+1]
          ops.append(T[F[r][0],F[r][1],len(legs[r])])
        t=-0.5*np.einsum(s+'->'+let[:N],*ops,optimize=True).real
        if abs(t).max()>1e-13: out.append(([F[r][0] for r in asg],[F[r][2] for r in asg],t))
    return out
  g1=np.zeros((3,3,3,3),complex);g2=g1.copy();h1=np.zeros((3,3,3,3,3),complex);h2=h1.copy();g0=[];hh=np.zeros((3,3,3))
  for i in range(3):
    Z=adj(z[i]); g0.append((series(F1,Z),series(F2,Z)))
    for a in range(3):
      g1[i,a]=deriv(F1,Z,[ad[a]]);g2[i,a]=deriv(F2,Z,[ad[a]])
      for b in range(3):
        h1[i,a,b]=deriv(F1,Z,[ad[a],ad[b]]);h2[i,a,b]=deriv(F2,Z,[ad[a],ad[b]])
    f=lambda v:(lambda r:2*math.log(math.sin(r)/r) if r>1e-3 else -r*r/3-r**4/90)(np.linalg.norm(v))
    e=2e-3 if np.linalg.norm(z[i])>2e-2 else 2e-3
    g=lambda v:(lambda r:-r*r/3-r**4/90-2*r**6/2835-r**8/18900-2*r**10/467775)(np.linalg.norm(v))
    for a in range(3):
      for b in range(3):
        hh[i,a,b]=(g(z[i]+e*(E[a]+E[b]))-g(z[i]+e*(E[a]-E[b]))-g(z[i]-e*(E[a]-E[b]))+g(z[i]-e*(E[a]+E[b])))/(4*e*e)
  return vert(2),vert(3),vert(4),g0,g1,g2,h1,h2,hh
def run(L,c,z,klist,wantW=False):
  V2,V3,V4,g0,g1,g2,h1,h2,hh=setup(z)
  P=2*np.pi*np.stack(np.meshgrid(*[np.arange(L)]*3,indexing='ij'),-1).reshape(-1,3)/L
  n=len(P); idx={tuple(np.round(p*L/2/np.pi).astype(int)):i for i,p in enumerate(P)}
  K=np.zeros((n,3,3,3,3),complex)
  for d_,r,t in V2: K[:,d_[0],:,d_[1],:]+=np.exp(1j*(P@(r[1]-r[0])))[:,None,None]*t
  K=K.reshape(n,9,9)
  import numpy.linalg as la
  R=[series(EXP,adj(c[i])) for i in range(3)]
  dc=np.stack([np.exp(1j*P[:,i])[:,None,None]*R[i]-np.eye(3) for i in range(3)],1) # n,3,3,3  dir,col,col
  dcm=dc.reshape(n,9,3)
  dz=np.stack([np.exp(1j*P[:,i])[:,None,None]*g0[i][0]-g0[i][1] for i in range(3)],1).reshape(n,9,3)
  G=np.zeros((n,9,9),complex);N=np.zeros((n,3,3),complex)
  for q in range(1,n):
    u,s,_=la.svd(dcm[q]);Q=u[:,3:]
    G[q]=Q@la.inv(Q.conj().T@K[q]@Q)@Q.conj().T
    N[q]=la.inv(dcm[q].conj().T@dz[q])
  res=[];W=0
  for k in klist:
    kv=2*np.pi*np.array(k)/L; q=np.array([idx[tuple((np.round(p*L/2/np.pi).astype(int)+np.array(k))%L)] for p in P])
    # contatto: V4(k,-k,p,-p); convenzione forma: indici esterni (uscente j, entrante i)
    P4=np.zeros((3,3,3,3),complex);G4=G.reshape(n,3,3,3,3)
    for d_,r,t in V4:
      ph=np.exp(1j*(kv@(r[0]-r[1])+P@(r[2]-r[3])))
      S=np.einsum('n,ncd->dc',ph,G4[:,d_[2],:,d_[3],:])      # <x_p x_p^*>
      P4[d_[1],:,d_[0],:]+=-0.5*np.einsum('abcd,dc->ba',t,S)/n
    # bolla: V3(k entrante, p entrante, q uscente)
    A=np.zeros((n,3,3,3,3,3,3),complex)
    for d_,r,t in V3:
      ph=np.exp(1j*(kv@r[0]+P@r[1]-P[q]@r[2]))
      A[:,d_[0],:,d_[1],:,d_[2],:]+=ph[:,None,None,None]*t
    A=A.reshape(n,9,9,9)
    # A[k,p,q*]; Pi=1/2 sum A_{i x y} conj(A_{j u v}) G_p[x,u] conj(G_q)[y,v]
    T=np.einsum('nixy,nxu->niuy',A,G);T=np.einsum('niuy,nyv->niuv',T,G[q].conj())
    P3=0.5*np.einsum('niuv,njuv->ji',T,A.conj())/n
    # ghost
    M1=np.stack([np.exp(1j*P[:,i])[:,None,None,None]*g1[i]-g2[i] for i in range(3)],1)  # n,i,a,col,col  (phi_p -> link)
    M1b=M1[q]
    Dq=dc[q].conj();Dp=dc.conj()
    up=np.einsum('nidc,niade->niace',Dq,M1); dn=np.einsum('nidc,niade->niace',Dp,M1b)
    t1=np.einsum('niace,nef->niacf',up,N);t2=np.einsum('niace,nef->niacf',dn,N[q])
    Pg=-np.einsum('niacf,njbfc->jbia',t1,t2)/n
    M2=np.stack([np.exp(1j*P[:,i])[:,None,None,None,None]*h1[i]-h2[i] for i in range(3)],1)
    m2=np.einsum('nidc,niabde,nec->iab',Dp,M2,N)/n
    H=np.zeros((3,3,3,3),complex)
    for i in range(3): H[i,:,i,:]=m2[i].T+hh[i].T
    P4=P4.reshape(9,9);Pg=(Pg+H).reshape(9,9)
    res.append((k,P4+P3+Pg))
    if wantW:
      g_=G[idx[tuple(np.array(k)%L)]]
      W+=np.trace(g_@(P4/4+P3/6+Pg/2)).real
  return res,W
