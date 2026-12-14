"""Outward centered DFT rows. Source: v11 band_energy.py."""
from fractions import Fraction as F
from functools import lru_cache
from mpmath.ctx_iv import MPIntervalContext
iv=MPIntervalContext();iv.dps=65
S=1<<96
def rational(x):return iv.mpf(x.numerator)/x.denominator

def endpoints(x):
    out=[]
    for index,(sign,man,exp,_) in enumerate(x._mpi_):
        n=-man if sign else man;shift=exp+96
        out.append(n<<shift if shift>=0 else (n//(1<<(-shift)) if index==0 else -(-n//(1<<(-shift)))))
    return out

@lru_cache(None)
def dft_rows():
    amp=iv.sqrt(iv.mpf(2)/15);rows=[]
    rows.append(([1/iv.sqrt(iv.mpf(15))]*15,[iv.mpf(0)]*15))
    for k in range(1,8):
        cp=[amp*iv.cos(2*iv.pi*k*m/15) for m in range(8)]
        sp=[iv.mpf(0)]+[amp*iv.sin(2*iv.pi*k*m/15) for m in range(1,8)]
        rows.append(([cp[abs(m)] for m in range(-7,8)],[sp[m] if m>=0 else -sp[-m] for m in range(-7,8)]))
    return rows

def discrete_bands(v,even):
    assert len(v)==15 and all(v[14-i]==(1 if even else -1)*v[i] for i in range(15))
    norm=sum(x*x for x in v);dc=F(sum(v)**2,15)
    low=rational(dc)
    for k in range(1,4):
        c,s=dft_rows()[k]
        if even:
            a=sum((c[i]*v[i] for i in range(15)),iv.mpf(0));b=iv.mpf(0)
        else:
            a=iv.mpf(0);b=sum((s[i]*v[i] for i in range(15)),iv.mpf(0))
        low+=a*a+b*b
    bounds=[F(x,S) for x in endpoints(low)]
    assert 0<=bounds[0]<=bounds[1]<=norm
    return {'B0':[dc,dc],'B_low':bounds,'B_full':[F(norm),F(norm)]}

