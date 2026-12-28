# Controllo indipendente di (34),(66),(76),(78) in un modello a tre variabili, coefficienti esatti.
# log-peso: -|x|^2/2 - gP - g^2 U + g^2 j2 + g^3 q5 + g^4 q6 ; P=c*x*y*z (Tr B=0, nessun primo caos)
from sympy import *
x,y,z,g=symbols('x y z g'); X=(x,y,z)
def df(n):
    r=1
    for t in range(n-1,0,-2): r*=t
    return r
def E(p):
    p=Poly(expand(p),*X); s=0
    for (a,b,c),k in p.terms():
        if a%2 or b%2 or c%2: continue
        s+=k*df(a)*df(b)*df(c)
    return s
factorial2_=factorial2
c=Rational(3,2)
P=c*x*y*z
U=x**4/5+2*x**2*y**2/3+y**2*z**2/7+z**4/3
j2=x**2/3-y**2/2+z**2/5
q5=x**3*y*z/2-x*y**3*z/3+ 2*x*y*z/5
q6=x**6/11+x**2*y**2*z**2/3-y**4/4+z**2*x**2/9
S1,S2,S3,S4=-P,-U+j2,q5,q6
# diretto: log E exp(g S1+g^2 S2+..)
m2=E(S2+S1**2/2)
m4=E(S4+S1*S3+S2**2/2+S1**2*S2/2+S1**4/24)
W1=m2; W2=simplify(m4-m2**2/2)
# via cambio quadratico: Q con pesi d'onda diversi (frazione (33) con m^2=1,2,5 letti su A=I)
w=(Rational(1),Rational(2),Rational(5)); sw=sum(w)
Q=[ w[0]/sw*c*y*z, w[1]/sw*c*x*z, w[2]/sw*c*x*y ]   # <x,Q>=P esatto
assert expand(sum(a*b for a,b in zip(X,Q))-P)==0
B=Matrix(3,3,lambda i,j: diff(Q[i],X[j])); assert B.trace()==0
H=expand(sum(q*q for q in Q)/2+S2+(B*B).trace()/2)
# -log det(I+gB)= -g tr B + g^2 trB^2/2 - g^3 trB^3/3 + g^4 trB^4/4
R3=expand(q5-(B**3).trace()/3); R4=expand(q6+(B**4).trace()/4)
D=lambda F,v: sum(diff(F,X[i])*v[i] for i in range(3))
def Qb(v,u): # simmetrica
    k=[w[i]/sw*c for i in range(3)]
    return [k[0]*(v[1]*u[2]+v[2]*u[1])/2,k[1]*(v[0]*u[2]+v[2]*u[0])/2,k[2]*(v[0]*u[1]+v[1]*u[0])/2]
Z=Q
mH=E(H); var=E(H**2)-mH**2
hess=sum(diff(H,X[i],X[j])*Z[i]*Z[j] for i in range(3) for j in range(3))
W2b=var/2+E(R4)-E(D(R3,Z))+2*E(D(H,Qb(X,Z)))+E(hess)/2
print('W1',W1,mH,'W2',W2,simplify(W2b), W1==mH, simplify(W2-W2b)==0)
# (66): caos di H
L=lambda F: sum(diff(F,v,2)-v*diff(F,v) for v in X)
Hc=expand(H-mH)            # gradi 2 e 4
H2=expand((L(Hc)+4*Hc)/2)  # -L H=2H2+4H4
H4=expand(Hc-H2); assert expand(L(H2)+2*H2)==0 and expand(L(H4)+4*H4)==0
S0=H2/2+H4/4; F=[diff(S0,v) for v in X]; A0=Matrix(3,3,lambda i,j: diff(F[i],X[j]))
print('(66)a',expand(sum(X[i]*F[i] for i in range(3))-A0.trace()-Hc)==0,
 'b',all(expand(sum(X[j]*A0[i,j]-diff(A0[i,j],X[j]) for j in range(3))-diff(H,X[i])+F[i])==0 for i in range(3)),
 'c',E(sum(f*f for f in F)+(A0*A0).trace())==var)
