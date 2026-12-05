"""Rebuild the global Goldbach shell receipts with endpoint-derived integer sieves."""
import argparse
from array import array
from collections import Counter
from itertools import takewhile
import json
from math import gcd, isqrt
from density import check as block_constants
from pathlib import Path

MIDPOINTS = (342, 3319, 3320, 3321, 2097153, 2097154, 75562772 // 2)


def odd_primes(limit):
    """flags[i] is primality of 2*i+1, within the requested endpoint."""
    n = (limit+1)//2
    flags = bytearray([1])*n
    flags[0] = 0
    for p in range(3, isqrt(limit)+1, 2):
        if flags[p//2]:
            start = p*p//2
            flags[start::p] = bytes((n-1-start)//p+1)
    return flags


def natural_bound(n):
    """Floor fourth root, with no estimate of the highest prime."""
    return isqrt(isqrt(n))


def new_counts():
    return dict(upper=0, unit=0, head_struck=0, h1=0, h2=0, h3=0,
                M0=0, M1=0, M2=0, Q=0, accepted=0, first_owner_loss=0)


def row(mid):
    E=2*mid
    B=mid-1
    z=natural_bound(B)
    flags=odd_primes(E-3)
    primes=[p for p in range(3,isqrt(B)+1,2) if flags[p//2]]
    # Disjoint stages: keep p itself; strikes on lower odd x start at p squared.
    size=(B+1)//2
    head=bytearray(size)
    hits=bytearray(size)
    # Descending writes leave the least proper divisor at each composite.
    owner_counts=Counter()
    owner_code=next((c for c in ('H','I','Q')
                     if isqrt(B).bit_length() <= 8*array(c).itemsize), None)
    owners=array(owner_code,[0])*size if owner_code else [0]*size
    for r in reversed(primes):
        start=r*r//2
        unit=array(owner_code,[r]) if owner_code else [r]
        owners[start::r]=unit*((size-1-start)//r+1)
    inc=bytes(min(i+1,255) for i in range(256))
    for p in primes:
        start=p*p//2
        if p<=z:
            head[start::p]=bytes([1])*((size-1-start)//p+1)
        else:
            hits[start::p]=hits[start::p].translate(inc)
    partitions={}
    direct=0
    first=None
    for x in range(3,B+1,2):
        p=E-x
        if not flags[p//2]:
            continue
        key=f'{p%12:02d},{x%12:02d}'
        if key not in partitions:
            partitions[key]=new_counts()
        a=partitions[key]
        a['upper']+=1
        owner=owners[x//2]
        if owner:
            assert x%owner==0 and owner*owner<=x
            owner_counts[owner]+=1
        assert bool(owner) != bool(flags[x//2])
        if flags[x//2]:
            direct+=1
            if first is None:
                first=[x,p]
        if x%3==0:
            continue
        a['unit']+=1
        if head[x//2]:
            a['head_struck']+=1
            continue
        h=hits[x//2]
        assert h<=3
        a['M0']+=1
        a['M1']+=h
        a['M2']+=h*(h-1)//2
        a['Q']+=int(h==2)
        a['accepted']+=int(h==0)
        if h:
            a['h'+str(h)]+=1
            a['first_owner_loss']+=1
        assert (h==0)==bool(flags[x//2])
    # Check Q independently by enumerating repeated r^2*t using proper reciprocal clips.
    # Count every cube separately. Head-cleared distinct triprimes give disjoint
    # triples r<s<t. These loops only visit the fourth-root-surviving cubic faces.
    repeat=Counter()
    cube=Counter()
    distinct=Counter()
    critical=Counter()
    example={}
    for r in primes:
        if r<=z:
            continue
        if r*r*(z+1)<=B:
            for t in range(z+1+(z%2), B//(r*r)+1, 2):
                if t==r or not flags[t//2]:
                    continue
                x=r*r*t
                if flags[(E-x)//2]:
                    repeat[f'{(E-x)%12:02d},{x%12:02d}']+=1
                    # A repeated root forces a rational stationary abscissa.
                    assert (2*r+t)**2-3*(r*r+2*r*t)==(r-t)**2
        if r**3>B:
            continue
        if flags[(E-r**3)//2]:
            cube[f'{(E-r**3)%12:02d},{r**3%12:02d}']+=1
        for s in takewhile(lambda s:r*s*s<B,primes):
            if s<=r:
                continue
            for t in range(s+2,B//(r*s)+1,2):
                if not flags[t//2]:
                    continue
                x=r*s*t
                if not flags[(E-x)//2]:
                    continue
                distinct[f'{(E-x)%12:02d},{x%12:02d}']+=1
                rad=(r+s+t)**2-3*(r*s+r*t+s*t)
                kind='rational' if isqrt(rad)**2==rad else 'irrational'
                critical[kind]+=1
                if kind not in example:
                    example[kind]=dict(x=x,p=E-x,factors=[r,s,t],derivative_radicand=rad)
    totals=Counter()
    for key,a in partitions.items():
        assert a['Q']==repeat[key] and a['h3']==distinct[key]
        assert 3*a['accepted']==3*a['M0']-3*a['M1']+2*a['M2']+a['Q']
        assert a['unit']==a['head_struck']+a['first_owner_loss']+a['accepted']
        totals.update(a)
    boundary=int(bool(flags[(E-3)//2]))
    assert direct==totals['accepted']+boundary
    assert direct+sum(owner_counts.values())==totals['upper']
    def chi4(residue):
        return 1 if residue%4==1 else -1
    chiral=Counter()
    for key,a in partitions.items():
        pmod,xmod=map(int,key.split(','))
        chiral[chi4(pmod)*chi4(xmod)]+=a['accepted']
    c6_all=sum(a['upper']*(1 if int(key.split(',')[1])%3 else -2)
               for key,a in partitions.items())
    assert c6_all==totals['unit']-2*(totals['upper']-totals['unit'])
    return dict(M=mid,E=E,E_mod_6=E%6,z=z,totals=dict(totals),
                lower_3_boundary=boundary,PA_PA_all=direct,least_lower_pair=first,
                full_LPF_owner_buckets=dict(sorted(owner_counts.items())),
                full_owner_union=sum(owner_counts.values()),
                c6_lower_projection_all_upper=c6_all,
                unit_chi4_product_PA=dict(chiral),ordered_pair_classes=partitions,
                cubic=dict(repeated_distinct_Q=repeat.total(),cubes=cube.total(),
                           distinct_triprimes=distinct.total(),distinct_by_stationary_roots=dict(critical),
                           examples=example))


def frames(m):
    """Transport a fixed upper prime, including boundary prime 3, across E -> E+2."""
    flags=odd_primes(2*m+2)
    def isprime(n):
        return n==2 or n>=3 and n%2 and bool(flags[n//2])
    def upper(m):
        return {p for p in range(m+1,2*m-2) if isprime(p)}
    def lpf(n):
        return next((p for p in range(3,isqrt(n)+1,2) if n%p==0),n)
    a,b=upper(m),upper(m+1)
    overlap=a&b
    transition=Counter()
    example=None
    for p in sorted(overlap):
        x=2*m-p
        key=('P' if isprime(x) else 'C')+('P' if isprime(x+2) else 'C')
        transition[key]+=1
        assert gcd(x,x+2)==1
        if key=='CC' and example is None:
            example=[p,x,lpf(x),x+2,lpf(x+2)]
    old=sum(isprime(2*m-p) for p in a)
    new=sum(isprime(2*(m+1)-p) for p in b)
    entry=sum(isprime(2*(m+1)-p) for p in b-a)
    exit_count=sum(isprime(2*m-p) for p in a-b)
    assert new-old==transition['CP']-transition['PC']+entry-exit_count
    return dict(M=m,W=old,next_W=new,intersection=len(overlap),transitions=dict(transition),
                new_witnesses=entry,exited_witnesses=exit_count,disjoint_owner_CC=example)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    data=dict(convention='Upper p in (M,2M-3], x=2M-p, four moments on gcd(x,6)=1 with proper strikes',
              midpoint_rows=[row(m) for m in MIDPOINTS],
              zero_pnt_block_transfer=block_constants(),
              common_upper_frames=[frames(m) for m in (342,3319,3320)])
    raw=json.dumps(data,indent=2,sort_keys=True)+'\n'
    path=Path(__file__).with_name('global.json')
    if args.write:
        path.write_text(raw)
    else:
        assert path.read_text()==raw
    print(f'Global PA–PA: {len(MIDPOINTS)} exact shells, every mod-12 row, cubic overlaps and frame identities checked.')


if __name__=='__main__':
    main()
