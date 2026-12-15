"""Verify projected_sign and the common displacement on the exact placed column sets."""
from collections import Counter
from math import isqrt
from itertools import combinations


def projection(n,grid,supply,terminal,full):
    from board_replay import lower_read, cube_root, frozen, pulse
    w=isqrt(n)
    raw,prices,credit,counts=Counter(),Counter(),Counter(),Counter()
    first={}
    j=0
    if full:
        z=cube_root(n*n+2*n)
        bank=frozen(z)
    for x,(early,mid,late) in grid.items():
        height,vlow=lower_read(x,early,mid,n)
        v=(1-len(mid))*(1-len(late))
        j+=v
        assert v+(len(late) if height<=w else 0)==vlow
        if height<=w:
            assert (not mid and (not early and height==1 or early==[height]))
            if late:
                p=late[0]
                r=x//(height*p)
                assert height*p*r==x
                if full:
                    assert z<p<=n and z<r and all(not pulse(q,r) for q in bank if q*q<=r)
                if height==1:
                    assert r>n and late==[p]
                    typ="pair"
                else:
                    assert r<=n and set(late)=={p,r}
                    credit[height]+=len(late)
                    typ="triprime_repeat" if p==r else "triprime_distinct"
                counts[typ]+=1
                first.setdefault(typ,[x,height,p,r])
        for p in early:
            prices[p]+=vlow
            raw[p]+=v
    assert all(prices[p]==raw[p]+credit[p] for p in prices)
    ret=sum(credit.values())
    assert ret==counts['triprime_repeat']+2*counts['triprime_distinct']
    cost=sum(prices.values())
    floor=supply-cost
    assert floor+ret==terminal
    moment=sum(q*d*d for q,d in prices.items())
    assert not moment or cost**2<moment
    rec=dict(floor=floor,debit=cost,credit=ret,counts=counts,projected_energy=moment,
             projected_test=supply>0 and moment<=supply*supply,first=first)
    if full:
        rec['relative']=displacements(n,grid,j,raw,prices,credit,terminal)
    return rec


def displacements(n,grid,j,raw,prices,credit,terminal):
    """Every later pair relative to a fixed live reference. Recompute post-strike from slots."""
    from board_replay import lower_read
    cols=sorted(prices)
    contacts=Counter()
    for x,(early,mid,late) in grid.items():
        if len(early)<2:
            continue
        _,v=lower_read(x,early,mid,n)
        for a,b in combinations(early,2):
            contacts[a,b]+=v
    # An address leaves at its first owner. The remaining price at q
    # never loses a correction from its unique early prime.
    work=Counter(raw)
    changes=relative=0
    triples=0
    example=None
    owner=Counter()
    billed=Counter()
    direct=Counter()
    for x,(early,mid,late) in grid.items():
        if early:
            _,v=lower_read(x,early,mid,n)
            owner[early[0]]+=v
            for q in early[1:]:
                billed[early[0],q]+=v
                direct[early[0],q]+=(1-len(mid))*(1-len(late))
    for i,p in enumerate(cols):
        assert work[p]+credit[p]==owner[p]
        j1=j-work[p]
        offsets=[]
        for q in cols[i+1:]:
            old=j-q*work[q]
            work[q]-=direct[p,q]
            new=j1-q*work[q]
            move=q*billed[p,q]-owner[p]
            assert new-old==move+credit[p]
            changes+=1
            offsets.append((q,new-old,move))
            if i==0:
                assert billed[p,q]==contacts[p,q]
        if offsets:
            r,actual,local=offsets[0]
            for q,a,l in offsets[1:]:
                assert a-actual==l-local
                relative+=1
                if example is None and a!=actual and credit[p]:
                    example=dict(p=p,q=q,r=r,common=credit[p],changes=[a,actual],
                                 lower=[l,local],difference=l-local)
            triples+=len(offsets)*(len(offsets)-1)//2
        j=j1
    assert j==terminal
    return dict(changes=changes,reference_differences=relative,
                implied_pairs=triples,example=example)
