# conteggio (81) riscritto da zero. forme = vettori interi su (p,q,r); fattore = (peso, [forme])
from itertools import combinations, permutations
from sympy import Matrix
p,q,r=(1,0,0),(0,1,0),(0,0,1)
add=lambda *v: tuple(sum(c) for c in zip(*v)); neg=lambda v: tuple(-c for c in v)
rk=lambda L: Matrix(L).rank() if L else 0
def test(F):
    forms=sorted({f for w,fs in F for f in fs})
    worst=99
    for k in (1,2,3):
        for S in combinations(forms,k):
            if rk(list(S))<k: continue
            E=list(S); inside=lambda f: rk(E+[f])==k
            c=sum(w for w,fs in F if all(inside(f) for f in fs))
            worst=min(worst,3*k-c)
    return worst
P=lambda *v:[(2,[t]) for t in v]
def cyc(ports):
    cur=[r];
    for v in ports[:-1]: cur.append(add(cur[-1],v))
    return [(1,[c]) for c in cur]
pq=add(p,q)
L={'var4':P(p,q,r)+[(2,[add(p,q,r)])],'var2':P(p),'R4 W':P(p,q,r),'R4 Haar':P(p,q),
'DR3 W':P(p,q,r)+[(1,[p,q])],'DR3 loc':P(p,q)+[(1,[p,q])],
'DH caos3':P(p,q,r)+[(1,[p,q]),(1,[pq,r])],'DH caos1':[(1,[p]),(2,[q]),(2,[p,q])],
'D2H caos2':P(p,q,r)+[(1,[p,r]),(1,[q,r])],'D2H media':P(p,q)+[(1,[p,q])]}
for k,F in L.items(): print(k,test(F))
print('R4 cicli',min(test(P(p,q)+cyc(o)) for o in set(permutations([p,neg(p),q,neg(q)]))))
print('DR3 cicli',min(test(P(p,q)+[(1,[p,q])]+cyc(o)) for o in permutations([p,q,neg(pq)])))
print('senza (79): var2',test([(4,[p])]),'caos1',test([(2,[p]),(2,[q]),(2,[p,q])]),'media',test(P(p,q)+[(2,[p,q])]))
