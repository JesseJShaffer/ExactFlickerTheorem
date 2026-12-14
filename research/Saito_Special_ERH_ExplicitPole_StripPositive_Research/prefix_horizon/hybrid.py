"""Exact boundary of the admissible same-scale hybrid, using a cubic minimum."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import json

def admissible(a, lam):
    """Test the full strip. Inputs are rational, a > 1/2, lam >= 0."""
    a, lam = F(a), F(lam)
    assert a > F(1,2) and lam >= 0
    c = a*a-F(1,4)
    if c >= F(1,4):
        return True
    b = 2*a*a*lam
    # P(u)=u^3+d*u^2-e*u+f on u>=c, with strictly increasing derivative.
    d,e,f = 1+b,c+b,b*c
    if 3*c*c+2*d*c >= e:
        return True
    # At the unique interior minimum, 27P = K-2 H^(3/2).
    K,H = 2*d**3+9*d*e+27*f,d*d+3*e
    return K*K >= 4*H**3

@lru_cache(maxsize=50000)
def cap(a,bits=60):
    """Return outward dyadic endpoints enclosing the exact maximum finite lambda."""
    a=F(a)
    assert F(1,4)<a*a<F(1,2) and a>0 and bits>=1
    lo,hi=0,1<<bits
    def good(k):return admissible(a,F(k,1<<bits))
    while good(hi):
        lo,hi=hi,2*hi
    while hi-lo>1:
        mid=(lo+hi)//2
        if good(mid):lo=mid
        else:hi=mid
    return F(lo,1<<bits),F(hi,1<<bits)

def cubic(a,lam,u):
    c=a*a-F(1,4)
    return u*(u*u+u-c)+2*a*a*lam*(u*u-u+c)

def failure_witness(a,lam):
    c=a*a-F(1,4)
    b=2*a*a*lam
    lo,hi=c,F(1)
    while True:
        mid=(lo+hi)/2
        if cubic(a,lam,mid)<0:return mid-c
        if 3*mid*mid+2*(1+b)*mid>=c+b:hi=mid
        else:lo=mid

def main():
    rows=[]
    points=sorted({F(k,1000) for k in range(501,708)}|{F(1,2)+F(1,10**k) for k in range(3,10)})
    for a in points:
        lo,hi=cap(a)
        t2=failure_witness(a,hi)
        c=a*a-F(1,4)
        assert cubic(a,hi,c+t2)<0
        assert admissible(a,c/(2*a*a)) and admissible(a,lo)
        rows.append(dict(a=str(a),lambda_lower=str(lo),lambda_upper=str(hi),upper_violating_t_squared=str(t2)))
    data=dict(evidence_class='CERTIFIED_FINITE',dyadic_bits=60,rows=rows)
    (Path(__file__).parent/'hybrid_law.json').write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
