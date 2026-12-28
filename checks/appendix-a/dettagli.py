# Controlli delle identita' dell'Appendice A (algebra soltanto, non le stime)
import numpy as np, itertools as it
rng=np.random.default_rng(1)
def ad(w): # algebra immaginaria dei quaternioni: [a,b]=2 a x b
    return 2*np.array([[0,-w[2],w[1]],[w[2],0,-w[0]],[-w[1],w[0],0]])
def fexp(A,n=40):
    S=np.eye(len(A));T=S.copy()
    for k in range(1,n): T=T@A/k; S=S+T
    return S
def T(w):
    A=ad(w);S=np.eye(3);X=S.copy()
    for k in range(1,40): X=X@A/(k+1); S=S+X
    return S
# A.6: T_w^{-1}(Ad f_y - f_x) = [w,(f_x+f_y)/2] + A0(w)(f_y-f_x), A0=(a/2)coth(a/2) pari
e=0
for _ in range(50):
    w=rng.normal(size=3)*.4; fx,fy=rng.normal(size=(2,3)); a=ad(w)
    lhs=np.linalg.solve(T(w),fexp(a)@fy-fx)
    # A0 = T(-w)... : (a/2)(e^a+1)(e^a-1)^{-1} = (1/2)(e^a+1) T^{-1}
    A0=.5*(fexp(a)+np.eye(3))@np.linalg.inv(T(w)); A0m=.5*(fexp(-a)+np.eye(3))@np.linalg.inv(T(-w))
    e=max(e,abs(lhs-(a@(fx+fy)/2+A0@(fy-fx))).max(),abs(A0-A0m).max(),abs(A0-np.eye(3)-a@a/12).max()-np.linalg.norm(a)**4/300)
print('ghost operator identity, evenness of A0: max error',e)
# A.1: estensione 3Psi(j)-2Psi(2j): seconda differenza nella faccia e all'interno
P=rng.normal(size=40);E=lambda j:P[j] if j>=0 else 3*P[-j]-2*P[-2*j]
d2=lambda f,j:f(j+1)-2*f(j)+f(j-1);p=lambda j:P[j]
print('face:',abs(d2(E,0)+2*d2(p,1)),' interior:',max(abs(d2(E,-j)-(3*d2(p,j)-2*(d2(p,2*j+1)+2*d2(p,2*j)+d2(p,2*j-1)))) for j in range(1,15)))
# A.1: la parita' negli assi diversi da j commuta con nabla_j: errori solo su strati ortogonali a j
n=6
for j in range(3):
    # f sui siti 0..n-1 riflesso x->-1-x (periodo 2n); g sui siti 0..n; in asse j G(-x)=-s g(x), cioe' riflessione x->-x
    shp=[n]*3;shp[j]=n+1;g=rng.normal(size=shp);f=np.diff(g,axis=j);s=[1,-1,1]
    F=f
    for a in range(3): F=np.concatenate([F,s[a]*np.flip(F,a)],a)
    G=g
    for a in range(3):
        if a!=j: G=np.concatenate([G,s[a]*np.flip(G,a)],a)
    G=np.moveaxis(G,j,0); G=np.concatenate([G[:n],-s[j]*G[n:0:-1]],0) # siti 0..n-1, poi x=n..2n-1 -> 2n-x
    D=np.moveaxis(np.roll(G,-1,0)-G,0,j);err=np.abs(D-F)>1e-12
    print('asse',j,'strati con errore, lungo j:',sorted({int(x) for x in np.argwhere(err)[:,j]}),'periodo',2*n)
# A.3 Duhamel: e^{-(A+B)}e^B e^A -1 lineare nel commutatore
def su2(v): t=np.linalg.norm(v); s=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]]); return np.cos(t)*np.eye(2)+1j*np.sin(t)/t*np.einsum('i,ijk',v,s)
r=[]
for eps in (1e-1,1e-2,1e-3):
    A=np.array([.9,0,0]);B=np.array([1.1,eps,0]); r.append(np.linalg.norm(su2(-(A+B))@su2(B)@su2(A)-np.eye(2))/eps)
print('Duhamel, rapporto con il commutatore:',np.round(r,4))
# A.8 enumerazione di tutti gli accoppiamenti di Wick dei termini ad albero di (W2f)
def pairings(l):
    if not l: yield []; return
    for i in range(1,len(l)):
        for q in pairings(l[1:i]+l[i+1:]): yield [(l[0],l[i])]+q
def rk(M): return np.linalg.matrix_rank(np.array(M,float)) if len(M) else 0
def run(name,legs,nodes,forbid,weightM=None):
    # legs: nomi; nodes(mom)-> lista (tipo,(forme)) e lista di uscite che non possono essere nulle; forbid: gruppi Wick-ordinati
    out=set()
    for pr in pairings(legs):
        if any(a in g and b in g for a,b in pr for g in forbid): continue
        mom={}
        for i,(a,b) in enumerate(pr):
            v=np.zeros(len(pr),int);v[i]=1;mom[a]=v;mom[b]=-v
        fac,zero=nodes(mom)
        if any(not z.any() for z in zero): out.add('uscita di Q a momento zero');continue
        f=[((tuple(mom[a]),),2) for a,b in pr]+[(tuple(map(tuple,x)),b) for x,b in fac]
        # vincolo di conservazione al vertice H: rango
        cons=[]  # la conservazione e' automatica: ogni riga porta v e -v
        forms=sorted({tuple(v) for x,_ in f for v in x})
        out.add(int(margin(f,forms,cons)))
    print(name,'margini (o zero):',out)
def margin(f,forms,cons):
    # lavora nel quoziente dei vincoli
    C=[c for c in cons if np.any(c)]
    base=rk(C);m=9
    for k in range(1,4):
        for S in it.combinations(forms,k):
            W=C+list(S);d=rk(W)-base
            if d==0: continue
            c=0
            for x,b in f:
                if all(rk(W+[v])==base+d for v in x): c+=b
            m=min(m,3*d-c)
    return m
def S5(m): z=m['z1']+m['z2'];return [((m['z1'],m['z2']),1),((z,),0)],[z]
run('DR3[Z] Wilson',['a','b','c','d','z1','z2'],S5,[])
def DH(m): z=m['z1']+m['z2'];return [((m['z1'],m['z2']),1),((z,m['y']),1),((z,),0),((z+m['y'],),0)],[z,z+m['y']]
run('DH3[Q(Y,Z)]',['a','b','c','y','z1','z2'],DH,[('a','b','c')])
def DH1(m): z=m['z1']+m['z2'];return [((m['z1'],m['z2']),1),((z,m['y']),1),((m['a'],),-1)],[z,z+m['y']]
run('DH1[Q(Y,Z)]',['a','y','z1','z2'],DH1,[])
def D2(m): z=m['z1']+m['z2'];w=m['w1']+m['w2'];return [((m['z1'],m['z2']),1),((m['w1'],m['w2']),1),((z,),0),((w,),0)],[z,w]
run('D2H2[Z,Z]',['a','b','z1','z2','w1','w2'],D2,[('a','b')])
def D0(m): z=m['z1']+m['z2'];w=m['w1']+m['w2'];return [((m['z1'],m['z2']),1),((m['w1'],m['w2']),1),((z,),-1)],[z,w]
run('M[Z,Z]',['z1','z2','w1','w2'],D0,[])
