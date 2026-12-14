from decimal import Decimal as D,localcontext
from fractions import Fraction as F
from math import isqrt
from post.guard import check,save,ROOT
import json
def log2_series(terms):
    # ln(2)=2*atanh(1/3). All terms positive.
    lo=sum((F(2,(2*k+1)*3**(2*k+1)) for k in range(terms)),F())
    tail=F(2,(2*terms+1)*3**(2*terms+1))*F(9,8)
    return lo,lo+tail
def log2_scaled_floor(a,b,scale):
    l=int(a*scale);h=int(b*scale)
    assert l==h
    return l
def main():
    seal=check();scale=10**115;a,b=log2_series(145)
    t=log2_scaled_floor(a,b,scale)
    with localcontext() as c:
        c.prec=155
        lo=F(c.ln(D(2)).next_minus());hi=F(c.ln(D(2)).next_plus())
        assert a<hi and lo<b and int(lo*scale)==int(hi*scale)==t
    vals=[]
    for N in (10,128,512,1024,262144):
        for m in [N*N+1,N*N+2*N-1,N*N+2*N]:
            low,rem=divmod(scale,m*m);high=low+bool(rem)
            assert F(low,scale)<=F(1,m*m)<=F(high,scale)
            with localcontext() as c:
                c.prec=155
                upper=F((D(1)/D(m*m)).next_plus());lower=F((D(1)/D(m*m)).next_minus())
                assert lower<=F(1,m*m)<=upper
            vals.append([m,str(low),str(high)])
    # Misround 2^66 sqrt(2) to next tick, test the squared-integer boundary.
    rad=2*(2**66)**2;v=isqrt(rad);assert v*v<=rad<(v+1)**2
    mutants=[(t+1)*b.denominator>b.numerator*scale,(v+1)**2>rad]
    # Directed Catalan lower increased by one tick at a nonintegral address.
    m=101;bad=scale//(m*m)+1;mutants.append(bad*m*m>scale)
    assert all(mutants)
    save('mutation_rounding.json',dict(seal=seal,precision_digits=115,ln2_lower_ticks=str(t),ln2_upper_ticks=str(t+1),catalan_integer_brackets=vals,sqrt2_66_floor=str(v),mutant_count=len(mutants),mutant_bounds_emitted=0))
if __name__=='__main__':main()
