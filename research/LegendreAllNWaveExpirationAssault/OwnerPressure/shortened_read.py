"""Generate the paid columns without using the full upper bank or any terminal labels."""
from collections import Counter
from math import isqrt
from hashlib import sha256


def limited(n,b,y,frozen,pulse):
    L=n*n
    U=L+2*n
    w=isqrt(U//(b+1))
    c=n//(b+1)
    assert y<=c<=w<=n and n<(c+1)*(c+1)
    bank=frozen(w)
    a={}
    excluded=set()
    for p in bank:
        if p>y:
            break
        for u in range(L//p+1,U//p+1):
            x=p*u
            if p<=b:
                excluded.add(x)
            elif x not in excluded:
                o,v=a.get(x,(p,x))
                for _ in range(x.bit_length()):
                    if not pulse(p,v):
                        break
                    v//=p
                assert not pulse(p,v)
                a[x]=(o,v)
    del excluded
    prior=Counter(p for p,v in a.values())
    labels={x:p for x,(p,v) in a.items() if v==1 or n<v}
    cuts=sorted(set([y,c,max(y,w//4),max(y,w//2),max(y,3*w//4),max(y,7*w//8),w]))
    unique=sorted(set([p for p,_ in a.values()]))
    if unique:
        exact=isqrt(U//unique[0])
        assert exact<=w
        if exact>=y:
            cuts=sorted(set(cuts+[exact]))
    old=y
    censuses=[]
    lost={}
    for cut in cuts:
        for p in bank:
            if old<p<=cut:
                for u in range(L//p+1,U//p+1):
                    x=p*u
                    owner=labels.pop(x,None)
                    if owner is not None and c<p:
                        v=a[x][1]
                        assert x==owner*v and pulse(p,v) and owner<=y
                        r=v//p
                        assert c<p<=r<=n and x==owner*p*r
                        assert all(not pulse(q,r) for q in bank if q*q<=r)
                        lost[x]=(owner,p,r)
        old=cut
        censuses.append((cut,Counter(labels.values())))
    return prior,labels,c,censuses,lost


def compare(n,b,y,cols,owners,frozen,pulse,cell,scale):
    prior,labels,c,censuses,lost=limited(n,b,y,frozen,pulse)
    assert prior==owners
    real={x:p for p,v in cols.items() for x in v}
    assert labels==real
    D=sum(prior.values())
    cuts=[]
    for cut,current in censuses:
        cap=isqrt(D*sum(cell(v*v,prior[p]) for p,v in current.items())//scale)
        assert cap>=sum(current.values())>=len(real)
        if cut==c:
            assert current==Counter(labels.values())+Counter(q for q,p,r in lost.values())
        cuts.append([cut,sum(current.values()),cap])
    repeated=sum(p==r for q,p,r in lost.values())
    return dict(c=c,cuts=cuts,exact_rows=len(labels),distinct_at_c=len(lost)-repeated,
                repeated_at_c=repeated,first_extra=next(iter(lost.items()),None),
                first_equal=next(((x,v) for x,v in lost.items() if v[1]==v[2]),None),
                witness_sha256=sha256(str(sorted(lost.items())).encode()).hexdigest())
