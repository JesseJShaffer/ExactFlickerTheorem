"""Independent downward checks at a common rational parameter and sampled clocks."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from math import isqrt
import json,sys
from mpmath.ctx_iv import MPIntervalContext
from bank import raw,Prefix,F,CTX,exact_mpf
from bank_build import DS,EXTRA,PAIRS
IV=MPIntervalContext();IV.dps=63
HERE=Path(__file__).resolve().parent
def bounds(v):return tuple(exact_mpf(t) for t in v._mpi_)
def char(p,d):
    if d%p==0:return 0
    if p==2:return 1 if (-d)%8 in (1,7) else -1
    v=pow(-d,(p-1)//2,p)
    assert v in (1,p-1)
    return 1 if v==1 else -1
def audit(output):
    bank=raw();mx=max(z['X']for z in bank['records'].values());lim=4096;log2=IV.log(2)
    pr=[n for n in range(2,lim+1) if all(n%d for d in range(2,isqrt(n)+1))]
    powers=[]
    for p in pr:
        n=p;e=1;l=IV.log(p)
        while n<=lim:
            v=l/(n*n);powers.append((n,p,e,v,v*l*e));n*=p;e+=1
    powers.sort()
    checks=[]
    for z in bank['records'].values():
        x=z['X'];h=min(x,lim);ds=z['D'];max_weight=1<<len(ds)
        a=b=IV.mpf(0);count=0
        for n,p,e,w,w2 in powers:
            if n>h:break
            coeff=1
            for d in ds:coeff*=1+char(p,d)**e
            a+=coeff*w;b+=coeff*w2;count+=1
        ia,ib=Prefix(z).sum_ticks(2)
        l=IV.log(h)
        # Compare against a direct partial source and independent integral upper on its remainder.
        gap1=max_weight*(1+l)/h if h<x else IV.mpf(0)
        gap2=max_weight*(l*l+2*l+2)/h if h<x else IV.mpf(0)
        if h==x:
            assert ia[0]<=bounds(a)[0]*F and bounds(a)[1]*F<=ia[1]
            assert ib[0]<=bounds(b)[0]*F and bounds(b)[1]*F<=ib[1]
        else:
            # A directed enclosure of the known direct partial sum + infinite tail wholly contains the compressed result.
            assert bounds(a)[0]*F<=ia[0]<=ia[1]<=bounds(a+gap1)[1]*F
            assert bounds(b)[0]*F<=ib[0]<=ib[1]<=bounds(b+gap2)[1]*F
        checks.append([ds,x,h,count,ia[1]-ia[0],ib[1]-ib[0]])
    # Verify fixed clock against the transcendental interval at both sides of every bin edge,
    # both sides of binary changes, and reproducible interior addresses over the entire range.
    probes={v for edge in bank['edges'] for v in (edge-1,edge,edge+1) if 2<=v<=mx}
    probes.update(v for k in range(mx.bit_length())for v in ((1<<k)-1,1<<k,(1<<k)+1)if 2<=v<=mx)
    seed=20261206
    for _ in range(1000):
        seed=(1103515245*seed+12345)%(1<<31);probes.add(2+((mx-1)*seed)//(1<<31))
    scale=1<<48;worst=0
    for n in sorted(probes):
        k=n.bit_length()-1;u=n<<15;i=u>>k;den=i<<k;r=((u-den)<<48)//den
        orient=lambda v: int((v*scale).a)
        ell=orient(log2*k)+orient(IV.log(IV.mpf(i)/(1<<15)))+r-(r*r+2*scale-1)//(2*scale)
        lo,hi=bounds(IV.log(n)*scale)
        assert ell<=lo<=hi<=ell+64
        worst=max(worst,-(-hi.numerator//hi.denominator)-ell)
    out={'evidence_class':'CERTIFIED_FINITE','sigma':2,'prefix_checks':checks,'independent_clock_probes':len(probes),
         'largest_clock_error_ceiling_ticks':worst,'mass_interval_width_unit_denominator':F,'clock_unit_denominator':scale}
    output.write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':audit(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'bank_audit.json')
