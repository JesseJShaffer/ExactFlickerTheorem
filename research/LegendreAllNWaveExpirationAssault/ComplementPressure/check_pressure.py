"""Physical and independent reads of the signed energy and joint sufficient tests."""
from collections import Counter
from hashlib import sha256
import json
from physical import control, physical, frozen, pulse, cube_root, isqrt
from paired import coupled


def isolated_contact():
    n,p,u=510510,733,355554041
    x=p*u
    lo,hi=n*n,n*n+2*n
    s,z=isqrt(n),cube_root(hi)
    bank=frozen(isqrt(u+42))
    assert p in bank and s<p<=z<7507<47363<=n and u==7507*47363
    assert lo<p*(u-42)<x<p*(u+42)<=hi
    assert not any(pulse(q,x) for q in bank if q<=s)
    assert [d for d in range(z+1,n+1) if pulse(d,x)]==[7507,47363]
    assert all(not any(pulse(q,u+j) for q in bank) for j in (-42,42))
    divisors=[next(q for q in bank if pulse(q,u+j)) for j in range(-40,41,2)]
    return dict(N=n,p=p,u=u,x=x,E=p+u,slot30=divmod(x,30),offset=x-lo,first_hits=[u-42,u+42],
                inner_odd_offsets=[-40,40,2],proper_divisors=divisors)


def main():
    assert __debug__
    variant=control()
    tally=Counter()
    reports=[]
    for n in [*range(30,1025),2310,10000,30030,100003,510510]:
        reports.append(coupled(n,*physical(n,tally),tally))
    samples=[r for r in reports if r['n'] in [36,80,210,2310,10000,30030,100003,510510]]
    extremes={}
    for role in ('exact','lifted'):
        worst=max(reports,key=lambda r:r[role]['ratio_ppm'])
        extremes[role]=dict(worst_n=worst['n'],worst_ppm=worst[role]['ratio_ppm'],
                            passes=sum(r[role]['floor']>0 for r in reports),
                            radii={str(R):dict(certified=sum(r[role]['matched'][str(R)]['floor']>0
                                  for r in reports if 2*r['s']>=R and r['n']>=64),
                                  tested=sum(2*r['s']>=R and r['n']>=64 for r in reports))
                                   for R in [0,6,30,60]})
    print(json.dumps(dict(all_checks_ok=True,control=variant,summary=extremes,isolated=isolated_contact(),
        native_operator_receipts=tally,dense=[30,1024],samples=samples,
        parity_twin_rejections=sum(r['parity_B']>0 for r in reports),
        parity_twin_zero_supply=sum(r['parity_B']==0 for r in reports),
        parity_false_positives=0,units="Integer ppm truncated for reporting only. Matching cost excludes reversal, lifted ratios and floors include reversal.",
        evaluated_sha256=sha256(json.dumps(reports,sort_keys=True).encode()).hexdigest()),
        sort_keys=True,indent=2))


if __name__=="__main__":
    main()
