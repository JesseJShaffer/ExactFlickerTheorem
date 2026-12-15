"""TurnGram and TurnContacts. Work on the same physical addresses as the digit read."""
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt


def gram(n, grid, b, supply, terminal, full):
    signed=Counter()
    absolute=Counter()
    diagonal=0
    columns=defaultdict(list)
    extra=0
    for x,(early,mid,outer) in grid.items():
        v=(1-len(mid))*(1-len(outer))
        for q in early:
            signed[q]+=v
            absolute[q]+=abs(v)
            diagonal+=q*v*v
            if full:
                columns[q].append(x)
        extra+=max(0,len(early)-1)*max(0,v)-int(len(early)>1 and v<0)
    assert supply==sum((1-len(s))*(1-len(t)) for _,s,t in grid.values())+extra
    assert terminal+sum(signed.values())==supply
    energy=sum(q*d*d for q,d in signed.items())
    off=sum(q*d*d for q,d in absolute.items())
    assert not energy or sum(signed.values())**2<energy
    root=0 if not energy else 1+isqrt(energy-1)
    certified=supply-max(1,root)+1
    assert certified<=terminal
    out=dict(supply=supply,diagonal=diagonal,EFT_ON=energy,EFT_OFF=off,
             signed_pass=supply>0 and energy<=supply*supply,
             unsigned_pass=supply>0 and off<=supply*supply,
             proven_floor=certified)
    if full:
        out.update(shared(n,grid,b,columns))
        assert energy==diagonal+out['single']+out['double']
    return out


def shared(n,grid,b,columns):
    # A lag is h=(y-x)/2. Distinct shared primes divide h. Two account
    # for the entire part of h beyond the original bank through b.
    from board_replay import lower_read, cube_root
    z=cube_root(n*n+2*n)
    labels={}
    signs={}
    lower={}
    for x,(a,s,t) in grid.items():
        if not a:
            continue
        labels[x]=frozenset(a)
        signs[x]=(1-len(s))*(1-len(t))
        if len(a)>1:
            lower[x]=lower_read(x,a,s,n)[1]
            assert lower[x]==signs[x]
    counts=[0,0,0]
    values=[0,0,0]
    example=None
    # Visit only contacts. Earliest shared label owns the pair.
    for q,col in columns.items():
        for x,y in combinations(col,2):
            h=(y-x)//2
            assert x+2*h==y and 0<h<n and h%q==0
            common=labels[x]&labels[y]
            if len(common)==1:
                counts[1]+=1
                values[1]+=2*q*signs[x]*signs[y]
                continue
            assert len(common)==2
            p=max(common)
            if q==p:
                continue
            d=q*p
            k,rem=divmod(h,d)
            assert z<d and rem==0 and 1<=k<=b
            term=2*(q+p)*lower[x]*lower[y]
            counts[2]+=1
            values[2]+=term
            if example is None and term:
                example=dict(x=x,y=y,h=h,q=q,p=p,k=k,term=term)
    assert counts[1]+2*counts[2]==sum(len(c)*(len(c)-1)//2 for c in columns.values())
    return dict(single=values[1],double=values[2],pairs_single=counts[1],
                pairs_double=counts[2],double_example=example)
