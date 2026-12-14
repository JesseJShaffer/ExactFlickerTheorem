"""Compute eligible distinct rough semiprime mass, using exact sign-resolved sums."""
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt
from progression import low_cuts, rect_mass
from common import S, DISPLAY, CONDUCTORS, interval, jacobi, prime_range, loglog_upper_ratio, ceildiv, log_lo

def enrich(plus, minus, extra=F(0)):
    pl,ph=plus
    ml,mh=minus
    # Extra mass is shared across the signs. Extremes place all of it on one side.
    return dict(split_split=interval(pl,ph+extra),inert_inert=interval(ml,mh+extra),
          C=interval(pl+ml,ph+mh+extra),T_a=interval(pl-mh-extra,ph+extra-ml),
          T_a_over_C=interval((pl-mh-extra)/(pl+mh+extra),(ph+extra-ml)/(ph+extra+ml)),
          match_mass=interval(4*pl,4*(ph+extra)))

def complete(d):
    y,z=d*d,d**8
    roots=[a for a in prime_range(y,isqrt(z)) if jacobi(a*a-1,d)>=0]
    events=defaultdict(list)
    for a in roots:
        events[a].append((a,-1))
        events[z//a].append((a,1))
    bounds={s:[0,0,0] for s in (-1,1)}
    prefix={s:[0,0] for s in (-1,1)}
    signs=[jacobi(v,d) for v in range(d)]
    stream=iter(prime_range(y,max(events)))
    p=next(stream,None)
    for x in sorted(events):
        while p is not None and p<=x:
            row=prefix[signs[p%d]]
            row[0]+=1
            row[1]+=S//p
            p=next(stream,None)
        for a, direction in events[x]:
            s=signs[a%d]
            count,low=prefix[s]
            high=low+count
            acc=bounds[s]
            acc[0]+=direction*count
            if direction==1:
                acc[1]+=low//a
                acc[2]+=ceildiv(high,a)
            else:
                acc[1]-=ceildiv(high,a)
                acc[2]-=low//a
    mass={s:(F(v[1],S),F(v[2],S)) for s,v in bounds.items()}
    return dict(D=d,coverage="entire clipped and shifted carrier",endpoint_bound=max(events),
                counts={str(s):v[0] for s,v in bounds.items()},**enrich(mass[1],mass[-1]))

def partial(d):
    y,z=d*d,d**8
    x=2*y
    signatures=[(jacobi(i,d),jacobi(i*i-1,d)) for i in range(d)]
    pref={s:[0,0] for s in (-1,1)}
    allprime={s:[0,0] for s in (-1,1)}
    sums={s:[0,0,0] for s in (-1,1)}
    cuts=low_cuts(d)
    prefixes={}
    def save():
        return {(sign,flag):tuple((pref if flag else allprime)[sign])
                for sign in (-1,1) for flag in (True,False)}
    prefixes[y]=save()
    idx=1
    for p in prime_range(y,cuts[-1]):
        while cuts[idx]<p:
            prefixes[cuts[idx]]=save()
            idx+=1
        sign,gate=signatures[p%d]
        allprime[sign][0]+=1
        allprime[sign][1]+=S//p
        count,lo=pref[sign]
        if p<=x:
            sums[sign][0]+=count
            sums[sign][1]+=lo//p
            sums[sign][2]+=ceildiv(lo+count,p)
        if gate>=0:
            pref[sign][0]+=1
            pref[sign][1]+=S//p
    while idx < len(cuts):
        prefixes[cuts[idx]]=save()
        idx+=1
    mass={s:(F(a[1],S),F(a[2],S)) for s,a in sums.items()}
    # Missing ordered LPF,GPF have b>x, a<b and ab<=Z. Bound the LPF
    # sum by disjoint multiplicative panels; each upper endpoint preserves
    # the reciprocal hyperbola clip in the GPF capacity.
    lo=y
    extra=F(0)
    while lo<isqrt(z):
        hi=min(2*lo,isqrt(z))
        extra+=loglog_upper_ratio(lo,hi)*loglog_upper_ratio(max(lo,x),z//lo)
        lo=hi
    ap=rect_mass(d,prefixes)
    combined={s:(max(mass[s][0],ap[s][0]),min(mass[s][1]+extra,ap[s][1])) for s in (-1,1)}
    assert all(0<=lo<=hi for lo,hi in combined.values())
    return dict(D=d,coverage="exact square subcarrier D²<a<b≤2D² plus full-carrier outer bounds",
                counts_in_square={str(s):v[0] for s,v in sums.items()},
                square=enrich(mass[1],mass[-1]),full=enrich(combined[1],combined[-1]),unsigned_only=enrich(mass[1],mass[-1],extra),
                missing_unsigned_upper=interval(F(0),extra))

def oriented():
    ds=[complete(d) for d in (7,11)]
    # Independent ordered double enumeration on a small complete test.
    d=7
    y,z=d*d,d**8
    ps=list(prime_range(y,z//(y+1)))
    count={1:0,-1:0}
    from bisect import bisect_right
    for i,a in enumerate(ps):
        if a*a>=z:break
        if jacobi(a*a-1,d)<0:continue
        sa=jacobi(a,d)
        count[sa]+=sum(jacobi(b,d)==sa for b in ps[i+1:bisect_right(ps,z//a)])
    assert ds[0]['counts']=={str(s):n for s,n in count.items()}
    rows=[partial(d) for d in CONDUCTORS]
    for r in rows:
        lo,hi=r['full']['T_a_over_C']
        assert max(-lo,hi)*1000<491*DISPLAY
    # Explicit constants in the joint bad-residue rectangle.
    alpha=F(2*log_lo(3)-3*(log_lo(2)+2),2*S)
    beta=F(log_lo(5)-log_lo(3)-2,S)
    h=F(486,10000)
    assert alpha*beta>F(3008,100000) and (alpha-h)*(beta-h)/2>h*h
    return dict(complete=ds,large=rows,large_absolute_ratio_upper='491/1000',
                exceptional_rectangle_C_liminf_strict_lower='3008/100000',
                h_liminf_if_uniform_half_ratio_strict_lower='486/10000')
