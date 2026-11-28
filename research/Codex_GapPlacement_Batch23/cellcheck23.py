"""Independent pointwise checks of the signed offering identity on off-grid shells of both parities."""
from collections import Counter
from math import isqrt
import subprocess
from native23 import build, receipt, source_path
from parity23 import exact_rows

ANCHORS=(30,60,210,420,840,2310)

def factor(n,primes):
    fs=[]
    for p in primes:
        if p*p>n:break
        while n%p==0:
            fs.append(p)
            n//=p
    if n>1:fs.append(n)
    return fs


def signed_offer_reference(s, primes, low):
    # Forward placements work for either parity of the shell index.
    owners=[[] for _ in range(s)]
    high=low+2*(s-1)
    for p in primes:
        first=low+(-low)%p
        if first%2==0:first+=p
        for j in range((first-low)//2,s,p):
            assert low+2*j<=high and p*p<=low+2*j
            owners[j].append(p)
    return owners


def audit(s,native,source,triples):
    ps=[p for p in range(3,s+1,2) if all(p%d for d in range(3,isqrt(p)+1,2))]
    cells={}
    low=s*s+1+(s%2);high=(s+1)**2-2+(s%2)
    offer_reference=signed_offer_reference(s,ps,low)
    for A in ANCHORS:
        for t in range(low//A,high//A+1):
            for lane in (1,3):
                for h in (2,4,8):
                    cells[A,t,lane,h]=[0]*5
    mixed_cube=Counter();z=isqrt(s)
    for n in range(low,high+1,2):
        factors=factor(n,ps)
        different=set(factors);prime=(len(factors)==1)
        offers=sum(p*p<=n for p in different)
        assert offer_reference[(n-low)//2]==sorted(p for p in different if p*p<=n)
        for h in (2,4,8):
            if not prime and factors[0]<=h*z:continue
            mixed=(len(factors)==3 and len(different)==2)
            triple=(len(different)==3 and len(factors)==3)
            if mixed:mixed_cube[n%4,h,'mixed']+=1
            if len(factors)==3 and len(different)==1:mixed_cube[n%4,h,'cube']+=1
            for A in ANCHORS:
                row=cells[A,n//A,n%4,h]
                for j,v in enumerate((1,offers,prime,mixed,triple)):row[j]+=v
    by=Counter();odd=extra=0
    for (A,t,lane,h),(T,Q,P,M,D) in cells.items():
        c=T-Q+M
        assert P==c+2*D and max(c,c%2)<=P
        e=max(Q-T,0);by[A,lane,h,e]+=1
        odd+=e%2
        extra+=max(c,c%2)-max(T-Q,0)
    for (lane,h),(m,c) in exact_rows(triples,s).items():
        assert (m,c)==(mixed_cube[lane,h,'mixed'],mixed_cube[lane,h,'cube'])
    raw=subprocess.check_output([native,str(s),'0',str(s),source],text=True) if s%2==0 else ''
    groups=0
    for line in raw.splitlines():
        items=line.split()
        if items[0]!='H':continue
        A,lane,j,total=map(int,items[1:5]);lane=2*lane+1;h=2<<j
        hist={int(k):int(v) for k,v in (x.split(':') for x in items[5:])}
        actual={e:cnt for (a,l,hh,e),cnt in by.items() if (a,l,hh)==(A,lane,h)}
        assert hist==actual and sum(hist.values())==total
        groups+=1
    assert groups==(36 if s%2==0 else 0)
    return dict(S=s,native_histograms_checked=groups,source_wave_rows_checked=s,cell_lane_depth_checks=len(cells),odd_excess_cells_across_charts=odd,
                extra_units_local_across_charts=extra,
                mixed_across_depths=sum(v for (l,h,k),v in mixed_cube.items() if k=='mixed'))


if __name__=='__main__':
    src=source_path();exe=build('legendre23');tri=build('triple23')
    receipt('cellcheck23',[audit(s,exe,src,tri) for s in (100,101,318,319,1002,1003,6402,10004,10005,30002)])
