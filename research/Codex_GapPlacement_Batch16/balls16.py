"""Exact conversions between rational endpoints and outward-rounded mpmath intervals."""
import math
from fractions import Fraction as Q
from functools import lru_cache
import gmpy2 as gp
from mpmath import iv

iv.dps=36
I=iv.mpf
def pt(q):
    v=Q(q);return I(v.numerator)/v.denominator
def component(b):
    sign,mant,exp,_=b
    return Q((-1 if sign else 1)*int(mant))*Q(2)**int(exp)
def ends(x):return tuple(map(component,x._mpi_))
def hull(lo,hi):return I([pt(lo).a,pt(hi).b])
def outer(x,scale=10**9):
    a,b=ends(x);return [math.floor(a*scale),math.ceil(b*scale)]
def erfc_iv(x):
    # Monotonicity plus directed MPFR at the exact dyadic input endpoints.
    lo,hi=ends(x);v=[]
    for q,r in ((hi,gp.RoundDown),(lo,gp.RoundUp)):
        with gp.context(precision=192,round=r):
            y=gp.mpfr(q.numerator)/q.denominator
            val=gp.erfc(y)
            if val < gp.mpfr('1e-70'):
                v.append(Q(0) if r==gp.RoundDown else Q(1,10**69))
            else:
                a,b=val.as_integer_ratio();v.append(Q(int(a),int(b)))
    return hull(*v)
