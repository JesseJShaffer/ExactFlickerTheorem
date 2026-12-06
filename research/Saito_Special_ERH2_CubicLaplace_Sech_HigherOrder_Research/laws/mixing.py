"""Exact boundary quartic, sharp mixing intervals, and rational branch controls."""
import argparse, json, math
from fractions import Fraction as F
from pathlib import Path
import sympy as sp

A_VALUES = [72, 75, 80, 85, 90, 95, 99]
Y_SUGGEST = [251021, 261510, 302203, 368005, 459129, 581637, 711469]
R = 10**6
y = sp.Symbol('y')

def quartic(a, mu, v):
    u=a*a-F(1,4)+v
    return 3*(1-mu)*(u**4-v*v)+4*a*a*mu*u*(u*u-3*v)

def sturm_nonnegative(a,mu):
    p=sp.Poly(quartic(a,mu,y),y)
    if p.eval(0)<=0 or p.LC()<=0:return False
    return p.count_roots(0,sp.oo)==0

def mix(a, y_guide):
    v=F(y_guide,R); u=a*a-F(1,4)+v
    A=3*(u**4-v*v);B=4*a*a*u*(u*u-3*v)
    upper=int(R*A/(A-B))+1
    lower=upper-1
    while not sturm_nonnegative(a,F(lower,R)):
        lower-=1
    assert upper-lower==1
    # Actual rational t by integer square root of the suggested y, checked directly.
    t=F(math.isqrt(v.numerator*10**18//v.denominator),10**9)
    fail=quartic(a,F(upper,R),t*t)
    assert fail<0
    return dict(a=str(a),mu_lower_ticks=lower,mu_upper_ticks=upper,x='1/2',violating_t=str(t),
                violation_exact=str(fail),lower_sturm_nonnegative=True)

def gate(a):
    return 2*a**4-4*a**2+1

def main():
    rows=[mix(F(a,100),yy) for a,yy in zip(A_VALUES,Y_SUGGEST)]
    binary=F.from_float(math.sqrt(1+1/math.sqrt(2)));down=F.from_float(math.nextafter(float(binary),0))
    assert down>1 and gate(down)<0<gate(binary)
    den=1<<120;lo=den;hi=2*den
    while hi-lo>1:
        k=(lo+hi)//2
        if gate(F(k,den))<0:lo=k
        else:hi=k
    # Independent Pell branch: consecutive convergents straddle sqrt 2.
    p,q=1,1
    while q<8*den:p,q=p+2*q,p+q
    roots=sorted((F(p,q),F(p+2*q,p+q)))
    assert roots[0]**2<2<roots[1]**2
    assert F(lo,den)**2<1+1/roots[1]<=1+1/roots[0]<F(hi,den)**2
    return dict(evidence_class='CERTIFIED_FINITE',scale=R,mixing=rows,
                k4={'binary64':str(binary),'previous':str(down),'binary64_polynomial':str(gate(binary)),
                    'previous_polynomial':str(gate(down)),'120_bit_lower':str(F(lo,den)),
                    '120_bit_upper':str(F(hi,den)),'Pell_sqrt2_bounds':list(map(str,roots))})
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('output',type=Path,nargs='?',default=Path(__file__).with_name('mixing.json'))
    args=parser.parse_args();args.output.write_text(json.dumps(main(),indent=2,sort_keys=True)+'\n')
