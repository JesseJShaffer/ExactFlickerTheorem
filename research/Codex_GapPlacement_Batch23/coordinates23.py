"""Exact shell reflection, its clipped wave counts, and production-coordinate probes."""
from collections import Counter
from math import isqrt, prod
import subprocess

from native23 import receipt


def wave_census(low, high, anchor, F, lane):
    """Prefix/tail of the odd chiral arithmetic progression using its common period."""
    period = anchor if anchor % 4 == 0 else 2*anchor
    rows = []
    for label, a, b in [('prefix',low,min(high,anchor-1)),('tail',max(low,anchor),high)]:
        if a > b:
            rows.append([label,0,0])
            continue
        slots = borrow = 0
        for residue in range(lane,period,4):
            cnt=(b-residue)//period-(a-1-residue)//period
            slots += cnt
            borrow += cnt*(residue%anchor > F%anchor)
        rows.append([label,slots,borrow])
    return rows


def measure(s):
    low, high = s*s+1, (s+1)**2-2
    F=low+high
    result={}
    for A in (30,60,210,420,840,2310):
        points={low,high}
        for t in (low//A,low//A+1,high//A-1,high//A):
            for v in (t*A-1,t*A+1,t*A+(F%A|1),t*A+(F%A|1)+2):
                if low<=v<=high and v%2:points.add(v)
        pts=sorted(points|{F-x for x in points})
        data=subprocess.check_output(['factor'],input=''.join(f'{n}\n' for n in pts).encode()).splitlines()
        probes=[]
        for n,line in zip(pts,data,strict=True):
            num,text=line.split(b':');fs=list(map(int,text.split()))
            assert fs==sorted(fs) and prod(fs)==n==int(num)
            d=fs[0];u,rem=divmod(n,d);tw,r=divmod(n,A);tr,rr=divmod(F-n,A)
            assert A*tw+r==d*u+rem and not rem
            assert tr==F//A-tw-(r>F%A) and rr==(F%A-r)%A
            assert u==1 or d<=isqrt(n)
            probes.append([n,tw,r,tr,rr,d,u,rem,sorted(Counter(fs).items())])
        counts=[wave_census(low,high,A,F,j) for j in (1,3)]
        assert sum(row[1] for lane in counts for row in lane)==s
        result[A]=dict(lane_prefix_tail=counts,probes=probes)
    return dict(fold=F,range=[low,high],charts=result)


if __name__=='__main__':
    receipt('coordinates23',{10**k:measure(10**k) for k in range(7,12)})
