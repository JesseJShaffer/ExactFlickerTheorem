"""Read the same #171 label bank from both product axes and measure ordered squares."""
from math import isqrt,prod
from collections import Counter,defaultdict


def first(v,bank,pulse):
    for p in bank:
        if p*p>v:
            break
        if pulse(p,v):
            return p
    return v


def axes(D,M,bank,pulse,registers):
    for a in range(D+1,M+1):
        v=a
        ff={}
        while v>1:
            p=first(v,bank,pulse)
            while pulse(p,v):
                v//=p
                ff[p]=ff.get(p,0)+1
        k,j,_,ell,_,s,B=registers(ff)
        assert k+j+ell-s==len(ff) and k+2*B+3*ell==sum(ff.values())
        if j+ell==0 and a//min(ff)<=D:
            yield a,min(ff),1-2*(k%2)


def ceil_root(x):
    return isqrt(x)+int(isqrt(x)*isqrt(x)<x)


def read(N,frozen,pulse,registers,crest,cuts):
    X=N*N
    m=N//3
    H=2*N-m
    J=N//2
    M=isqrt(2*N)
    D=isqrt(isqrt(N))
    bank=frozen(M)
    samples={}
    rows=defaultdict(list)
    for a,q,sgn in axes(D,M,bank,pulse,registers):
        for b in range(N//a+1,2*N//a+1):
            assert b>D
            p=a*b
            g=0
            for j in range(max(J,X//p)+1,min(N,(X+2*N)//p)+1):
                addr=p*j
                time=min(m,addr-X)-max(0,addr-X-H)
                g+=(crest(j)-crest(j-1))*time
            rows[b].append((q,a,sgn*g*(prod([p]*20).bit_length()-1)))
    buckets=defaultdict(Counter)
    for b,raw in rows.items():
        r=first(b,bank,pulse)
        group=Counter()
        for q,a,z in raw:
            group[q]+=z
        prefix=signed=rhs=lift=tie=0
        c=buckets[b.bit_length()]
        for q in sorted(group):
            t=group[q]
            jump=t*(prefix+prefix+t)
            if q<=r:
                signed+=t
                rhs+=jump
                if r==q:
                    tie+=t
            lift+=abs(jump)
            prefix+=t
        assert rhs==signed*signed and lift>=rhs
        if tie and 'tie' not in samples:
            samples['tie']=dict(b=b,lp=r,products=[[a,a*b,z] for q,a,z in raw if q==r],
                                 signed=signed,strict=signed-tie)
        c.update(rows=1,used=sum(q<=r for q,a,z in raw),signed=signed,raw=prefix,
                 strict=signed-tie,tie_groups=int(tie!=0),guard_abs=sum(abs(z) for q,a,z in raw if q<=r),
                 off_abs=sum(abs(z) for q,a,z in raw),tight_abs=abs(signed),sq=rhs,
                 grouped=sum(t*t for q,t in group.items() if q<=r),prefix_abs=lift)
    total={k:sum(v[k] for v in buckets.values()) for k in next(iter(buckets.values()))}
    ref=cuts.get(D) or cuts[str(D)]
    assert (total['signed'],total['guard_abs'],total['used'])==(ref['frontier'],ref['frontier_abs'],ref['frontier_rows'])
    for out,key in [('exact_cs','sq'),('ordered_cs','prefix_abs')]:
        total[out]=sum(ceil_root(d['rows']*d[key]) for d in buckets.values())
        assert total[out]>=total['tight_abs']
    return dict(D=D,total=total,trace=samples,dyadic=dict(buckets))


def run(labels,frozen,pulse,registers,crest):
    return dict(rows={n:read(n,frozen,pulse,registers,crest,obj['cuts']) for n,obj in labels['rows'].items()},
        scope="Even N samples on j>N/2. Integer charges in units of a single crest change. OFF discards the #066 order, strict drops equal least sources. ON and ON-square retain the full signed crossing. The ordered CS measurement extends to all first sources after taking the absolute increment of the grouped prefix square.")
