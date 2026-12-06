"""Test the branch at 1/sqrt(2) using Pell arithmetic and independent interval precisions."""
import json,sys
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
from mpmath.ctx_iv import MPIntervalContext
from hybrid import admissible,cap,cubic,failure_witness
HERE=Path(__file__).resolve().parent
def rational(x):
    sign,m,e,_=x
    return (-1 if sign else 1)*m*F(2)**e
def main():
    # q+p sqrt(2) = (1+sqrt(2))^k. Both sides eventually share one binary64 encoding.
    q,p=1,0;out=[]
    represented=F(6369051672525773,1<<53)
    for k in range(1,95):
        q,p=q+2*p,q+p
        if k not in (23,24,45,46,57,58,93,94):continue
        a=F(p,q)
        assert q*q-2*p*p==(-1)**k
        exact=a**4-F(1,4)  # U^2-V^2 at x=t=1/2
        assert (exact>0)==(2*p*p>q*q)
        same=(abs(a-represented)<F(1,1<<54))
        if k>=45:assert same
        if exact<0:
            lo,hi=cap(a,50)
            w=failure_witness(a,hi)
            assert admissible(a,lo) and cubic(a,hi,a*a-F(1,4)+w)<0
        out.append(dict(k=k,a=str(a),pell=q*q-2*p*p,corner_K2_numerator_sign=1 if exact>0 else -1,
                        same_binary64_rounding=same))
    ivs=[]
    for dps in (30,70,110):
        v=MPIntervalContext();v.dps=dps
        x=1/v.sqrt(2);y=v.sqrt(2)/2
        xl,xu=map(rational,x._mpi_);yl,yu=map(rational,y._mpi_)
        assert xl*xl<=F(1,2)<=xu*xu and yl*yl<=F(1,2)<=yu*yu
        ivs.append((max(xl,yl),min(xu,yu)))
    assert all(l*l<=F(1,2)<=h*h for l,h in ivs)
    assert (F(12072,10000)-F(1,2))**2>F(1,2)
    for d in (163,427,643,1007,1307,1451,1723,10007,20011):
        for k in range(1,7 if d<10000 else 5):
            n=d**k;x=isqrt(n);assert x*x<=n<(x+1)**2
    rec=dict(evidence_class='CERTIFIED_FINITE',rational_boundary_cases=out,precisions_decimal=[30,70,110],integer_root_checks=50,
             exact_corner='x=t=1/2 and a^2=1/2 gives U^2-V^2=0',binary64_rounds_to=str(represented))
    (HERE/'irrational_audit.json').write_text(json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
