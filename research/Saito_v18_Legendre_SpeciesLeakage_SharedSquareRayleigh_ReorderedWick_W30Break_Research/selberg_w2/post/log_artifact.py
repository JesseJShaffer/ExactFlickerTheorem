"""Independent 85-digit logarithm audit and exact basis boundary checks."""
from physical import *
from decimal import Decimal,localcontext

def main():
    seal()
    numbers=set(range(1,32769))
    boundaries=[]
    for n in (128,256,512,1024,2048,4096,8192,16384,32768):
        h,_=heads(n)
        numbers.update(h)
        numbers.update([n*n,n*n+2*n,n*n+4*n])
        for b in (1,2,6,30):
            z=isqrt(2*n//b)
            assert b*z*z<=2*n<b*(z+1)**2
            boundaries.append((n,b,z))
    maxwidth=0
    with localcontext() as ctx:
        ctx.prec=85
        for n in sorted(numbers):
            lo,hi=ln(n)
            if n==1:
                assert lo==hi==0
                continue
            # Decimal.ln is correctly rounded to nearest; its adjacent decimals
            # bracket the mathematical logarithm regardless of the rounding tie.
            z=Decimal(n).ln()
            l,u=F(z.next_minus()),F(z.next_plus())
            assert F(lo,S)<=l<=u<=F(hi,S), n
            maxwidth=max(maxwidth,hi-lo)
    # Adjacent integers on opposite sides of sqrt(2)*2^180 have the same
    # binary64 image. Their exact Gram determinants have opposite signs.
    q=1<<180
    a=isqrt(2*q*q)
    assert a*a<2*q*q<(a+1)*(a+1)
    spd=Inertia()
    try:
        assert spd.check([[2*q*q,a],[a,1]])
        assert not spd.check([[2*q*q,a+1],[a+1,1]],True)
        assert spd.check([[1,1,0],[1,1,0],[0,0,2]],True)
        assert not spd.check([[1,1,0],[1,1,1],[0,1,2]],True)
    finally:spd.close()
    dump(ROOT/'receipts/selberg_log_artifact.json',dict(evidence_class='CERTIFIED_FINITE',
         checked_integer_logs=len(numbers),sqrt2_adjacent_integer_gram_test_bits=180,singular_schur_mutations=2,reference_decimal_digits=85,strictly_contained_except_exact_log_one=True,
         fixed_point_bits=190,maximum_log_interval_width_in_units=maxwidth,integer_sqrt_basis_boundaries=boundaries))
if __name__=='__main__':main()
