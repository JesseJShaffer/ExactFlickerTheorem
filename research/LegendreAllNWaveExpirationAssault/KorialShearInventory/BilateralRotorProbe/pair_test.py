"""Early bilateral tilt, synchronized composite exclusion, and a projection stress test."""
from collections import Counter
from math import isqrt

from fold import UNIT, pulse
from readout import bill, result, weight


def tilted(n,rows,c,kept,removed,z,M):
    # First mark a radius using only the two discarded strips, before net counts.
    hit={}
    for i,j in c["mate"].items():
        hit[i]=int(any(p in removed for p in rows[i][0]))
    physical=c["mate"]
    low=[i for i in physical if i<n]
    high=[physical[i] for i in low]
    # Destroy midpoint matching while retaining the same two sets of arms.
    shifted={}
    for a,b in zip(low,high[1:]+high[:1]):
        shifted[a]=b
        shifted[b]=a
    assert set(shifted)==set(physical)
    orient,restored,directed=assign(physical,rows,c,kept,removed,z,M,hit)
    _,shuffled,_=assign(shifted,rows,c,kept,removed,z,M,hit)
    sync,synced=remove_sync(n,rows,c,kept,removed,z,M)
    return dict(orient=orient,orient_tensor=restored,shift_tensor=shuffled,sync=sync),directed,synced


def assign(link,rows,c,kept,removed,z,M,hit):
    v=Counter(c["net"])
    raw=sum(c["raw"][p] for p in removed)
    B=c["B"]
    directed=0
    for i,j in link.items():
        if not hit[i] or hit[j]:
            continue
        directed+=1
        for sign,t in ((-1,i),(1,j)):
            ps,k,g,credit,d=rows[t]
            B+=sign*credit
            for p in ps:
                v[p]+=sign*(1 if p>z else 1-len(ps)+k)
                if p in removed:
                    raw+=sign
    oriented=bill(B,raw,v,kept,z,M)[0]
    restored=result(B,sum(v[p] for p in removed),*oriented[4:7])
    assert oriented[0]<=restored[0]<=B-sum(v.values())<=2*c["P"]
    return oriented,restored,directed


def remove_sync(n,rows,c,kept,removed,z,M):
    # A shared strike is witnessed at the same label on the radius and midpoint.
    v=Counter(c["net"])
    B=c["B"]
    raw=sum(c["raw"][p] for p in removed)
    synced=0
    for i,j in c["mate"].items():
        if i>=j:
            continue
        simultaneous=any(pulse(p,n-i) and pulse(p,n*(n+1)) for p in rows[i][0])
        assert simultaneous==bool(set(rows[i][0]) & set(rows[j][0]))
        if not simultaneous:
            continue
        synced+=1
        for t in (i,j):
            ps,k,g,credit,d=rows[t]
            B-=1+credit
            for p in ps:
                v[p]-=1 if p>z else 1-len(ps)+k
                raw-=p in removed
    assert B-sum(v.values())==c["P"]
    sync=bill(B,raw,v,kept,z,M)[0]
    assert sync[0]<=c["P"]
    return sync,synced


def projected(c,res,z,M,core):
    # Deliberately invalid comparator. Retain the same scalar active set and heads.
    _,_,B,D,F,R,_,_=core
    power=lost=0
    for p,left in res.items():
        t,u,v,w=c["bins"][p]
        norm=(t-v)**2+(u-w)**2
        ceil=0 if not norm else 1+isqrt(norm-1)
        e=max(0,ceil-M)
        lost+=left-e
        power+=weight(p,z)*e*e
    candidate=result(B,D,F,R,power)
    return dict(margin=candidate[0],lost=lost,energy=power,
                invalid_cs=R*power<UNIT*sum(res.values())**2,
                overcounts=candidate[0]>c['P'])
