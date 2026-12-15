"""Read the complete PrimeEX slot support, then swap short products with their complements."""
from collections import Counter
from itertools import combinations
from math import isqrt,prod
from signed_shell import collect,frozen,pulse,registers

def products(ps):
    for j in range(len(ps)+1):
        for t in combinations(ps,j):
            yield prod(t)

def paired(n,r,R,k,W):
    assert R*prod([2*R*R]*(k-1)) <= n and k>=2
    c=Counter()
    example={}
    bank=frozen(n)
    raw=Counter()
    for x,a,f in collect(n,bank,pulse):
        if min(f)<=r:
            continue
        c["screened"]+=1
        if any(v>=2 for v in f.values()):
            c["repeated"]+=1
        support=sorted(f)
        c["rank_"+str(len(f))]+=1
        if len(f)<k:
            continue
        c["charged"]+=1
        top=support[-1]
        tt=support[:k-1]
        assert top>tt[-1] and tt[-1]<=n
        D=prod(tt)
        assert pulse(top*D,x) and D*R*R<=n*n
        hits=0
        for d in products(tt):
            assert pulse(d,x) and pulse(D//d,x)
            assert min(d,D//d)*R<=n
            if d*R<=n:
                hits+=1
                raw[d]+=1
        assert 2*hits>=prod([2]*(k-1))
        c["ON_witnesses"]+=hits
        c["OFF_one_owner"]+=1
        if not example or hits<example["short"]:
            example=dict(x=x,wave_slot=divmod(x,W),gpf=top,labels=tt,cofactor=x//top,
                         powers=list(f.items()),short=hits,readout=registers(f))
    for d,hits in raw.items():
        lo=n*n//d
        hi=(n*n+2*n)//d
        assert hits<=hi-lo and d*R<=n
    return dict(n=n,r=r,R=R,k=k,anchor=W,counts=c,example=example)

def complement_batch():
    return [paired(*args) for args in [(210,1,1,5,210),(2310,2,1,6,30),
              (30030,2,2,5,30),(100003,3,2,6,210)]]

if __name__=="__main__":
    for d in complement_batch():
        print(d['n'],d['counts'],d['example'])
