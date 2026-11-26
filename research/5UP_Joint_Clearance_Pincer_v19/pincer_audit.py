#!/usr/bin/env python3
"""Independent exact-arithmetic checks of the new identities, not Goldbach scans."""
from fractions import Fraction as F
from itertools import product
from math import prod

def potential(A,P,c):
    d=prod(F(p-1,p) for p in P)
    B=sum(prod(F(p-2+int((a-b)%p==0),p) for p in P) for a in A for b in A)
    return B-2*c*len(A)*d+c*c

def recurse(A,P,e,h,J,c):
    base=J*potential(A,P,c)
    if not P:return base,F(0)
    p,*tail=P
    w=[potential([a for a in A if a%p!=u],tail,c) for u in range(p)]
    assert sum(w)*F(1,p)==potential(A,P,c)
    k,s=divmod(J,p)
    rs=[(e+h*t)%p for t in range(s)]
    err=sum(w[u] for u in rs)-F(s,p)*sum(w)
    assert abs(err)<=F(s*(p-s),p)*(max(w)-min(w))
    rem=F(0)
    for r in range(min(p,J)):
        j=(J-1-r)//p+1;er=e+h*r;B=[a for a in A if a%p!=er%p]
        b,v=recurse(B,tail,er,h*p,j,c)
        assert b==j*w[er%p]
        rem+=v
    return base,err+rem

def main():
    checks=0; splits=0
    for A,P,c,e,J in product(([11,17,23],[11,13,17,19],[101,113,137,149]),((3,5,7),(5,7,11)),(1,2,3),range(0,10,2),range(1,13)):
        h=2
        base,err=recurse(A,P,e,h,J,c)
        direct=sum((sum(all((e+h*t-a)%p for p in P) for a in A)-c)**2 for t in range(J))
        assert base+err==direct
        checks+=1
        if J>1:
            j=J//2;bl,el=recurse(A,P,e,h,j,c);br,er=recurse(A,P,e+h*j,h,J-j,c)
            assert bl+br==base and el+er==err;splits+=1
    # Exact sharp arc oscillation inequality on all small integer phase weights.
    arc=0
    for p in range(2,7):
        for w in product(range(3),repeat=p):
            for s in range(p):
                vals=[sum(w[(i+j)%p] for j in range(s))-F(s,p)*sum(w) for i in range(p)]
                assert max(map(abs,vals))<=F(s*(p-s),p)*(max(w)-min(w));arc+=1
    print(f'exact telescoping checks: {checks}; fixed-bank physical splits: {splits}; cyclic residual bound checks: {arc}')
if __name__=='__main__':main()
