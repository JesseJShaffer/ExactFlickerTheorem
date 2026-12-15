"""LPF counters before upper screening. Integer enclosures for all positive quotients."""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from hashlib import sha256
from math import isqrt
from shortened_read import compare
from signed_control import run as signed_test
from pathlib import Path
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'ContactReserve'))
from contact_replay import window, rung, frozen, pulse

Z = 10**18


def cell(a,b):
    if not b:
        assert not a
        return 0
    return (Z*a+b-1)//b


def cube(n):
    l,h=1,n+1
    for _ in range(n.bit_length()+2):
        m=(l+h)//2
        if m*m*m<=n*n+2*n:
            l=m
        else:
            h=m
    assert l+1==h
    return l


def close(xs,L):
    # Count ordered pairs by clipping both ends, then by reflection about each x.
    left=sum(i-bisect_right(xs,x-L) for i,x in enumerate(xs))
    count=len(xs)+2*left
    assert count==sum(bisect_left(xs,x+L)-bisect_right(xs,x-L) for x in xs)
    return count


def group(n,b,labels,owners,cols,t):
    L=max(1,n//512)
    prior,energy,near,front,off,total,diag=0,0,0,0,0,0,0
    bins=defaultdict(lambda:[0,0])
    active=0
    for p in labels:
        g=owners[p]
        xs=cols.get(p,())
        d=len(xs)
        if d:
            assert g
            active+=1
        prior+=g
        total+=d
        off+=p*d*d
        diag+=p*d
        cn=close(xs,L)
        near+=cell(cn,g)
        front+=cell(d*d-cn,g)
        energy+=cell(d*d,g)
        row=bins[p.bit_length()]
        row[0]+=g
        row[1]+=cell(d*d,g)
    raw=sum(cell(1,p) for p in labels)
    off2=raw*off
    on2=prior*energy
    assert off2>=Z*total*total and on2>=Z*total*total
    assert energy<=near+front<=energy+len(labels)
    # Integer floors of rigorous upper bounds also bound the integral count.
    band=sum(isqrt(r*s*Z)+1 for r,s in bins.values())//Z
    assert band>=total
    cap=isqrt(on2//Z)
    return dict(rows=t,composites=total,owner_mass=prior,occupied=active,
                OFF=isqrt(off2//Z),ON=cap,ON_dyadic=band,
                off_diag_ppm=diag*1000000//max(1,off),
                ON_near_ppm=1000000*prior*near//(Z*max(t*t,1)),
                ON_far_ppm=1000000*prior*front//(Z*max(t*t,1)),
                ON_error_ppm=1000000*(on2-Z*total*total)//(Z*max(total*total,1)),
                far_gate=bool(1000*prior*front<=999*Z*t*t and 1000*prior*near<Z*t*t),
                close_width=L)


def profile(n,b,y,bank,tally,do_short=False):
    A,P,labels,_,owners,tags,trace=window(n,b,y,bank)
    # A second, source-first strike clock obtains g_p using only marks through y.
    occupied=set()
    prior=Counter()
    L=n*n
    U=L+2*n
    for p in bank:
        if p>y:
            break
        for u in range(L//p+1,U//p+1):
            x=p*u
            if x not in occupied:
                if p>b:
                    prior[p]+=1
                occupied.add(x)
    assert prior==owners
    del occupied
    cols=defaultdict(list)
    twins=defaultdict(list)
    example=None
    for x,ps in A.items():
        if not ps:
            assert x in P
            continue
        p=ps[0]
        assert pulse(p,x) and x==p*(x//p)
        cols[p].append(x)
        k,j,_,ell,*_=tags[x]
        pure=j==ell==0
        if not (pure and k==3):
            twins[p].extend([x]*(1+int(pure and k==2)))
        if example is None and n>=10000:
            example=[x,x-L,x//210,x%210,p,x//p,x%p,tags[x]]
    C=len(A)-len(P)
    out=group(n,b,labels,owners,cols,len(A))
    assert out['composites']==C
    assert all(len(v)<=prior[p] for p,v in cols.items())
    short=None
    if do_short and b in (2,7):
        short=compare(n,b,y,cols,prior,frozen,pulse,cell,Z)
        assert short['distinct_at_c']<=trace['credit'] and short['repeated_at_c']<=len(labels)
        tally.update(residual_reads=1,exact_owner_matches=short['exact_rows'],
                     missed_distinct=short['distinct_at_c'],missed_equal=short['repeated_at_c'])
    thin=C+C//199
    twin=group(n,b,labels,owners,twins,sum(map(len,twins.values())))
    assert twin['ON']>=twin['rows'] and not twin['far_gate']
    tally.update(thinned_positive=int(C>=199),shells=1,physical_rows=len(A),generated_primes=len(P),
                 on_pass=int(out['rows']>out['ON']),off_pass=int(out['rows']>out['OFF']),
                 thinned_on_pass=int(thin>out['ON']),thinned_off_pass=int(thin>out['OFF']),
                 zero_prime_false_passes=int(C>out['ON']),twin_false_passes=int(twin['rows']>twin['ON']))
    return dict(n=n,b=b,y=y,physical=out,primes=len(P),thinned_rows=thin,
                zero_prime_rows=C,twin=twin,partial=short,upper_credit=trace['credit'],rsc_digest=trace['rsc_sha256'],address=example,
                equality_of_prior_and_read=(owners==Counter({p:len(v) for p,v in cols.items()})))


def check():
    tally=Counter()
    rows=[]
    for n in range(8,257):
        bank=frozen(n)
        rows.append(profile(n,2,max(2,rung(n)),bank,tally))
    cases=[]
    signed=[]
    for n in (210,2310,10000,100003,510510):
        bank=frozen(n)
        signed.append(signed_test(n,bank,frozen,pulse,cube,window,cell,Z))
        tally.update(signed_owner_rows=signed[-1]['checked'])
        for b,y in ((2,rung(n)),(7,max(7,rung(n))),(cube(n),n)):
            cases.append(profile(n,b,y,bank,tally,True))
    controls_only = {k:tally.pop(k) for k in
        ('thinned_on_pass','thinned_off_pass','thinned_positive','twin_false_passes','zero_prime_false_passes')}
    assert not (controls_only['twin_false_passes'] or controls_only['zero_prime_false_passes'])
    return dict(all_checks_ok=True,scale=Z,native_operator_receipts=dict(tally),control_results=controls_only,
        dense=[8,256],dense_sha256=sha256(json.dumps(rows,sort_keys=True).encode()).hexdigest(),
        conditioning='T at b=2,7 and y=floor(n^(4/9)), or A_z at b=floor(cbrt(n*n+2*n)) and y=n',
        controls='thin adds floor(C/199) prime units to C. twin drops P-1 and P-3, doubles P-2. Other rows and prior prices fixed.',
        cut_key=['last prime test through','possible marked composites','prior Gram integer cap'],
        address_key=['x','offset','wave210','slot210','p','u','rem','RSC indices'],
        scope='Finite diagnostic. The cube carrier has prior weights equal to the observed LPF counts.',
        samples=cases,signed=signed)


if __name__=='__main__':
    assert __debug__
    print(json.dumps(check(),sort_keys=True,indent=2))
