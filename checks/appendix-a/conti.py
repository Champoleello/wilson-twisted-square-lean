# 1) condizione 3dimE-c(E)>=1 su tutte le famiglie, sottospazi generati da sottoinsiemi delle forme (piu' le uscite dei Q a peso zero)
import itertools as it, numpy as np
from fractions import Fraction as Fr
def rk(M): return 0 if not M else np.linalg.matrix_rank(np.array(M,float))
p,q,r=(1,0,0),(0,1,0),(0,0,1)
ad=lambda *v:tuple(sum(x) for x in zip(*v)); ne=lambda v:tuple(-x for x in v)
P=lambda *v:[((x,),2) for x in v]; mx=lambda a,b,k:[((a,b),k)]
def cyc(vs,base=r):
  o=[];s=base
  for v in vs: o.append(((s,),1)); s=ad(s,v)
  return o
F={'Var4':[P(p,q,r)+P(ad(p,q,r))],'Var2':[P(p)],'R4W':[P(p,q,r)],'R4H':[P(p,q)],
'R4cyc':[P(p,q)+cyc(x) for x in set(it.permutations((p,ne(p),q,ne(q))))],
'DR3W':[P(p,q,r)+mx(p,q,1)],'DR3c':[P(p,q)+mx(p,q,1)],'DR3cyc':[P(p,q)+mx(p,q,1)+cyc(x) for x in it.permutations((p,q,ne(ad(p,q))))],
'DH3':[P(p,q,r)+mx(p,q,1)+mx(ad(p,q),r,1)],'DH1':[[((p,),1),((q,),2)]+mx(p,q,2)],'D2H2':[P(p,q,r)+mx(p,r,1)+mx(q,r,1)],'D2Hm':[P(p,q)+mx(p,q,1)]}
Fno={'Var2':[[((p,),4)]],'DH1':[P(p,q)+mx(p,q,2)],'D2Hm':[P(p,q)+mx(p,q,2)]}
def test(fs):
  forms=sorted({v for f,_ in fs for v in f}|{ad(p,q)}); m=9
  for n in range(1,4):
    for S in it.combinations(forms,n):
      d=rk(list(S))
      if d<n: continue
      c=sum(b for f,b in fs if all(rk(list(S)+[v])==d for v in f)); m=min(m,3*d-c)
  return m
print({k:min(test(f) for f in v) for k,v in F.items()}); print('senza Ward',{k:min(test(f) for f in v) for k,v in Fno.items()})
# 2) massimi degli esponenti (r=n^x,s=n^y), q=n^(1/3)
g=[Fr(i,60) for i in range(61)];h=Fr(3,2);Q=Fr(1,3)
A=max(min(x+y,h-y/2)+max(0,Q-x/2)+max(0,Q-y/2) for x in g for y in g if x<=y)
B=max(min(x+y,h-max(x,y)/2)-x/2+max(0,Q-y/2) for x in g for y in g)
print('(43):',A,' variazione w:',B)
# 3) parametri dell'induzione
for e in (Fr(1,10),Fr(1,100)):
  a=Fr(4,3)+e;d=e/100
  print('A',float(3*d+3-2*a-Fr(1,3)),float(7*d+1+Fr(1,3)-a),float(1+Fr(1,3)+5*d-a),'sqrt kappa',float((1+Fr(1,3)+5*d-a)/4),float(-e/10))
d=Fr(1,400);M=Fr(5,2)*d+Fr(1,80)
print('B: M',float(M),'<1/50; ell^1/8 da n^',float(Fr(1,48)),'; kappa cond',float(7*d+1+Fr(1,40)-Fr(8,5)),'; sqrt kappa',float((1+2*M-Fr(8,5))/4),'; piccolo lato',float(-Fr(4,5)+Fr(1,2)+3*M))
