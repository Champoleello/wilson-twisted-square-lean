# massimizzazione degli esponenti su griglia razionale; lunghezze n^s, 0<=s<=1; beta=n^(4/3+e)
from fractions import Fraction as Fr
G=[Fr(i,60) for i in range(61)]
q=Fr(1,3)
a=lambda r:max(r,q+r/2)
def mx(f,dom): return max((f(*d),d) for d in dom)
pairs=[(r,s) for r in G for s in G if r<=s]; allp=[(r,s) for r in G for s in G]
f=lambda v:(str(v[0]),[str(t) for t in v[1]])
print('(60) atteso 4/3:',f(mx(lambda r,s:min(r+s,Fr(3,2)-s/2)+max(0,q-r/2)+max(0,q-s/2),pairs)))
print('(61) atteso 2:',f(mx(lambda r,s:min(r,Fr(3,2)-Fr(3,2)*s)+a(r)+a(s),pairs)))
print('(73) atteso 1:',f(mx(lambda r,s:min(r+s,Fr(3,2)-max(r,s)/2)-r/2+max(0,q-s/2),allp)))
print('(73) media, atteso 1/2:',f(mx(lambda r,s:r/2+max(0,q-r/2),[(r,r) for r in G])))
print('(70) S3^3/(g^6 V) atteso 1:',f(mx(lambda r,s:(r+s)-s,pairs)))
g=-Fr(2,3)  # esponente di g a eps=0
for nome,e in dict(g2n43=2*g+Fr(4,3),g3n2=3*g+2,g4n52=4*g+Fr(5,2),g6n4=6*g+4,g3n32q=3*g+Fr(3,2)+q,gsqrtnM=g+Fr(1,2)+Fr(1,6),g2nM2=2*g+1+Fr(1,3),W1err=2*g+1,W2err=4*g+Fr(5,2),tau2=4*g+3).items(): print(nome,e)
