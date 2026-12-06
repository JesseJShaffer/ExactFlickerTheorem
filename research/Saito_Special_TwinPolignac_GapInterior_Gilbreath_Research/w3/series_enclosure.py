"""Absolute pair/triple singular series from finite correction factors and rigorous Euler tails."""
from forecast import *
S=1<<128
def base_products(B):
    sieve=bytearray(b'\1')*(B+1)
    for p in range(2,isqrt(B)+1):
        if sieve[p]:sieve[p*p::p]=bytes((B-p*p)//p+1)
    intervals=[[S,S],[S,S]]
    for p in range(5,B+1,2):
        if not sieve[p]:continue
        for interval,(num,den) in zip(intervals,((p*(p-2),(p-1)**2),(p*p*(p-3),(p-1)**3))):
            interval[0]=interval[0]*num//den
            interval[1]=-(-interval[1]*num//den)
    result=[]
    # Each local deficit is 1/(p-1)^2 or 3/(p-1)^2+2/(p-1)^3.
    for (lo,hi),tail in zip(intervals,(F(1,B-1),F(3*B+2,B*(B-1)))):
        result.append([F(lo,S)*(1-tail),F(hi,S)])
    return result
def run():
    B=10**6;pair,triple=base_products(B)
    common=[triple[0]/pair[1],triple[1]/pair[0]]
    a,b=universal_ratio();assert a<=common[0]<=common[1]<=b
    rows=[]
    for d in range(2,211,2):
        s2,s3,terms=series(d)
        rows.append(dict(d=d,S2_factor=str(s2),sum_S3_factor=str(s3),S2_bounds=[str(x*s2)for x in pair],
           sum_S3_bounds=[str(x*s3)for x in triple],sum_S3_over_S2_bounds=[str(x*s3/s2) for x in common]))
    crossings=[]
    with localcontext() as ctx:
        ctx.prec=70
        for old,new in ((6,30),(30,210)):
            a,t,_=series(old);b,u,_=series(new)
            l=(Decimal(b.numerator*a.denominator)/Decimal(b.denominator*a.numerator)).ln()*Decimal(10).ln()
            vals=[v*(u/b-t/a) for v in common]
            crossings.append(dict(old=old,new=new,log10_X_display=[format(Decimal(v.numerator)/Decimal(v.denominator)/l,'.9f') for v in vals]))
    dump(ROOT/'receipts/w3_euler_factors.json',dict(evidence_class='CERTIFIED_FINITE',prime_product_cutoff=B,
        dyadic_precision=128,base_common_intervals=[[str(x) for x in p]for p in (pair,triple)],rows=rows,
        crossover_model=dict(evidence_class='OPEN',assumption='Pair singular series times independent Poisson interior void, evaluated at endpoint density. Log10 values are rounded decimal displays of a model.',rows=crossings)))
if __name__=='__main__':run()
