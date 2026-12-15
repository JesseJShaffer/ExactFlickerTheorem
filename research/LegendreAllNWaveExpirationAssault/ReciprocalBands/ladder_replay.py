"""Nested root screens. Every surviving composite retains its actual exterior source."""
from collections import Counter
from fractions import Fraction as Q
from math import prod, isqrt
from signed_shell import frozen, collect, floor_root, pulse, registers


def branch(n, k, bank):
    b, y = floor_root(n,k), floor_root(n*n,2*k-1)
    ps = [p for p in bank if b<p<=y]
    assert prod([b+1]*k)>n and prod([y]*(2*k-1))<=n*n
    assert b<=y and y*y<=n
    a = sum((Q(1,p) for p in ps),Q(0))
    S = Q(0)
    columns = {}
    plain = paid = Q(0)
    L,U = n*n,n*n+2*n
    sites={}
    terms={1}
    for j in range(1,k):
        terms={p*d for p in ps for d in terms}
        assert sum((Q(1,m) for m in terms),Q(0))<=prod([a]*j)
        for m in terms:
            assert m<=n and prod([m]*(2*j+1))<=prod([n]*(2*j))
            D=isqrt(n//m)
            assert D*D*m<=n<prod([D+1]*(4*j+2))
            h=sum((Q(1,d) for d in range(1,D+1)),Q(0))
            lo,hi=L//m,U//m
            inactive=set()
            for p in bank:
                if p*p>hi:
                    break
                for i in range(lo//p+1,hi//p+1):
                    v=p*i
                    assert pulse(p,v) and lo<v<=hi and L<m*v<=U
                    inactive.add(v)
            bill=((hi-lo)*h+4*D*D)/(h*h)
            plain+=hi-lo
            paid+=min(hi-lo,bill)
            S+=Q(j,m)
            assert hi-lo-len(inactive)<=bill
            for u in range(lo+1,hi+1):
                if u not in inactive:
                    x=m*u
                    assert n<u and x not in sites
                    sites[x]=(m,u)
        columns[j]=len(terms)
        if not terms:
            break
    if a<1:
        assert S*(1-a)*(1-a)<=a
    return (b,y,sites,dict(b=b,y=y,columns=columns,reciprocal=str(a),weighted=str(S),
                           raw_columns=int(plain),gram_round_down=paid.numerator//paid.denominator))


def simultaneous(n):
    bank=frozen(n)
    cuts={k:branch(n,k,bank) for k in range(3, min(n.bit_length()+1,11))}
    seen=set()
    for b,y,sites,stat in cuts.values():
        assert seen.isdisjoint(sites)
        seen.update(sites)
    rows={k:Counter() for k in cuts}
    prime=0
    for x,A,f in collect(n,bank,pulse):
        p=next(iter(f))
        if p==x:
            prime+=1
            continue
        for k,(b,y,sites,stat) in cuts.items():
            if p<=b:
                continue
            c=rows[k]
            c['b_clear_composite']+=1
            if p<=y:
                c['OFF']+=1
            late=sum(y<q<=n for q in f)
            assert (late==0)==(x in sites)
            if not late:
                m,u=sites[x]
                assert A==u and m*u==x and 1<m<=n
                assert prod([q for q in f if q<=n for _ in range(f[q])])==m
                j=sum(f.values())-1
                assert 1<=j<k
                c['ON']+=1
                c['depth_'+str(j)]+=1
                if 'sample' not in stat:
                    t,r=divmod(x,210)
                    stat['sample']=dict(x=x,t=t,W=210,r=r,p=p,u=x//p,rem=0,
                                        m=m,ext=u,RSC=registers(f),sources=f)
    out={}
    for k,(b,y,sites,stat) in cuts.items():
        c=rows[k]
        assert c['ON']==len(sites)<=stat['gram_round_down']
        out[k]=dict(stat,counts=c,screen=prime+len(sites))
    return dict(primes=prime,exclusive_composites=len(seen),cuts=out)


def ladder_batch():
    return {n:simultaneous(n) for n in (11,18,210,2310,10007,30030,100003,510510)}

if __name__=='__main__':
    import json
    print(json.dumps(ladder_batch(),sort_keys=True))
