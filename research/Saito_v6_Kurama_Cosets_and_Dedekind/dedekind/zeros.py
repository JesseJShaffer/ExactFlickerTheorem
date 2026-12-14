from fractions import Fraction as F
from math import isqrt
from common import ceildiv, interval, jacobi

def zero_free(d):
    """On real s in [1/2,1], enclose L(s,chi)/s via the first-period prefix integral."""
    prec=10**16
    total=0
    prefix=[0]
    for n in range(1,d+1):
        total+=jacobi(n,d)
        prefix.append(total)
    assert total==0
    low_value=min(prefix)
    if low_value==0:
        return dict(D=d,region='all real s>0',reason='nonnegative periodic prefix and first prefix positive')
    mean=F(sum(prefix[:d]),d)
    assert mean>0
    local=F(0); low_centered=F(0)
    for step in prefix[:d]:
        local+=step-mean
        low_centered=min(low_centered,local)
    assert local==0
    den=128
    left=den//2
    def powers(n):
        # Outward root bounds for n^(-1/den), then outward multiplication
        # from n^(-1/2) to n^(-1) at all grid points.
        b,c=prec//n,ceildiv(prec,n)
        for _ in range(den.bit_length()-1):
            b=isqrt(b*prec)
            c=isqrt(c*prec)+1
        first=isqrt(prec**2//n)
        lo=[first];hi=[first+1]
        for _ in range(left,den):
            lo.append(lo[-1]*b//prec)
            hi.append(ceildiv(hi[-1]*c,prec))
        return lo,hi
    def certify(periods):
        end=periods*d
        vals=[0]*(den-left)
        oldlo,oldhi=powers(1)
        for n in range(1,end):
            newlo,newhi=powers(n+1)
            sign=prefix[n%d]
            for i in range(den-left):
                k=left+i
                if sign>0: vals[i]+=sign*(oldlo[i+1]-newhi[i+1])*den*k
                elif sign<0: vals[i]+=sign*(oldhi[i]-newlo[i])*den*(k+1)
            oldlo,oldhi=newlo,newhi
        lows=[]
        for i,v in enumerate(vals):
            k=left+i
            m=mean*F(oldlo[i+1]*den,prec*(k+1))
            m+=low_centered*F(oldhi[i],prec*end)
            lows.append(F(v,prec*k*(k+1))+m)
        return lows
    for periods in (1,2,4,8):
        cells=certify(periods)
        if min(cells)>0:break
    first=len(cells)
    while first>0 and cells[first-1]>0:first-=1
    assert first<len(cells)
    return dict(D=d,region_lower=str(F(left+first,den)),region_upper='1',
                L_over_s_lower_ticks=interval(min(cells[first:]),min(cells[first:]))[0],
                periods=periods,grid_denominator=den)
