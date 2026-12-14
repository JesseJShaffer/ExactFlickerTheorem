"""Exact rational/irrational branch and physical semiprime checks on the signed spine."""
import argparse
from fractions import Fraction as F
import json
from math import isqrt
from pathlib import Path


def square_root(x):
    if x<0:
        return None
    a=isqrt(x.numerator)
    b=isqrt(x.denominator)
    return F(a,b) if a*a==x.numerator and b*b==x.denominator else None


def roots(level,v):
    """The return type distinguishes a real nonsquare discriminant from a negative one."""
    discriminant=level*(level-8*v*v)
    if discriminant < 0:
        return dict(discriminant=str(discriminant), real_branches=[])
    r=square_root(discriminant)
    if r is None:
        return dict(discriminant=str(discriminant), inner_square=False,
                    real_branches=['irrational near-axis coordinate','irrational outer coordinate'])
    branches=[]
    for t in sorted(set((level-2*v*v+s*r)/2 for s in (-1,1))):
        u=square_root(t)
        assert t>=0 and (t+v*v)**2==level*(t-v*v)
        branches.append(dict(u_squared=str(t),positive_u=str(u) if u is not None else None))
    return dict(discriminant=str(discriminant),inner_square=True,real_branches=branches)


def omega(n):
    """Exact number of factors, counting multiplicity, through the shrinking square horizon."""
    count=0
    d=2
    while d*d<=n:
        while n%d==0:
            count+=1
            n//=d
        d=3 if d==2 else d+2
    return count+int(n>1)


def physical(m):
    offsets=[]
    for r in range(1,m-2):
        x,p=m-r,m+r
        if x%2==0:
            continue
        n=m*m-r*r
        assert x>=3 and p>x and x*p==n
        # The native switch is minus conjugate inversion after its 45-degree chart.
        # U and V below are sqrt(2) times its signed coordinates.
        U=F(-2*n*(p+x),p*p+x*x)
        V=F(2*n*(x-p),p*p+x*x)
        assert V/U==F(r,m)
        assert (U*U+V*V)**2==4*n*(U*U-V*V)
        assert square_root(1-F(n,m*m))==F(r,m)
        if omega(n)==2:
            assert omega(x)==omega(p)==1
            offsets.append(r)
    return dict(M=m,offset_count=len(offsets),least_radius=min(offsets),largest_radius=max(offsets))


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--write',action='store_true')
    args=a.parse_args()
    slices={str(v):roots(F(2),v) for v in (F(1,3),F(2,5),F(1,2),F(3,5))}
    assert slices['2/5']['real_branches']==[dict(u_squared='6/25',positive_u=None),
                                            dict(u_squared='36/25',positive_u='6/5')]
    for u2 in (F(6,25),F(36,25)):
        assert (u2+F(4,25))**2==2*(u2-F(4,25))
    cases=[physical(m) for m in (342,3319,3320,3321)]
    assert [r['offset_count'] for r in cases]==[30,68,92,142]
    raw=json.dumps(dict(axis_slices=slices,physical_spine_semiprimes=cases),indent=2)+'\n'
    p=Path(__file__).with_name('spine.json')
    if args.write:
        p.write_text(raw)
    else:
        assert raw==p.read_text()
    print('Signed spine: exact branch tests and independently factored MUR products verified.')


if __name__=='__main__':
    main()
