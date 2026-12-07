"""Band-by-band ordinary-PNT reference. All bounds and all comparisons use integers."""
import csv
import gzip
import json
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SCALE = 1 << 104
BANDS = [(2, 99), (100, 499), (500, 999), (1000, 1999), (2000, 4999),
         (5000, 10000), (10001, 25000), (25001, 50000), (50001, 99900),
         (99901, 100000), (100001, 150000), (150001, 200000), (200001, 250000),
         (249901, 250000), (2, 10000), (2, 100000), (2, 250000)]

def ceildiv(a, b):
    return -((-a) // b)

def unit_log(a, b):
    """Bounds in SCALE ticks for ln(a/b) at 1 <= a/b <= 2."""
    assert b <= a <= 2*b
    n, d = a-b, a+b
    lo, hi = n*SCALE//d, ceildiv(n*SCALE, d)
    lo2, hi2 = lo*lo//SCALE, ceildiv(hi*hi, SCALE)
    low_sum = high_sum = 0
    for j in range(41):
        low_sum += lo//(2*j+1)
        high_sum += ceildiv(hi, 2*j+1)
        lo = lo*lo2//SCALE
        hi = ceildiv(hi*hi2, SCALE)
    # 0<=z<=1/3; after 41 terms next odd power is 83.
    return (2*low_sum, 2*(high_sum+ceildiv(9*hi, 8*83)))

LN2 = unit_log(2, 1)

@lru_cache(maxsize=64)
def integer_log(n):
    k=n.bit_length()-1
    a,b=unit_log(n,1<<k)
    return a+k*LN2[0], b+k*LN2[1]

def decimal_interval(a,b,digits):
    factor=10**digits
    def fmt(i):
        return str(i//factor)+'.'+str(i%factor).zfill(digits)
    return [fmt(a[0]*factor//a[1]),fmt(ceildiv(b[0]*factor,b[1]))]

def roots():
    ps=[p for p in range(3,500,2) if all(p%q for q in range(2,isqrt(p)+1))]
    rows=[]
    for p in ps:
        roots=[r for r in range(p) if (r*r+1)%p==0]
        assert len(roots)==(2 if p%4==1 else 0)
        # Check every physical nonzero coordinate a independently.
        for a in range(1,p):
            actual=[k for k in range(p) if (a*a+k*k)%p==0]
            assert actual==sorted((a*r)%p for r in roots)
        rows.append([p,roots])
    assert gcd(6,3)==3 and (6*6+3*3)%3==0
    assert gcd(3,1)==1 and (3*3+1)%2==0
    return dict(odd_primes_tested=len(rows),minus_primes=sum(p%4==3 for p,r in rows),
                plus_primes=sum(p%4==1 for p,r in rows),projective_roots=rows,
                nonzero_first_coordinate_cases=sum(p-1 for p,r in rows),
                gaussian_primitive_parity_mutations=[dict(N=6,k=3,n=45,removed='coprimality',factor=3),
                                                     dict(N=3,k=1,n=10,removed='opposite parity',factor=2)])

def run():
    groups={}
    seen=set()
    with gzip.open(ROOT/'b/density_by_shell.csv.gz','rt') as f:
        for row in csv.DictReader(f):
            n,j,s,p=map(int,(row['N'],row['J'],row['slots'],row['primes']))
            assert (n,j) not in seen and 0<=p<=s
            seen.add((n,j))
            if n<2:
                assert not s
                continue
            # Every represented address lies strictly between N² and (N+1)².
            # Each expected 1/log term is enclosed by the endpoints of this shell.
            lower=2*integer_log(n)[0]; upper=2*integer_log(n+1)[1]
            elo=s*SCALE*SCALE//upper; ehi=ceildiv(s*SCALE*SCALE,lower)
            for a,b in BANDS:
                if a<=n<=b:
                    v=groups.setdefault((a,b,j),[0]*5)
                    for i,inc in enumerate((1,s,p,elo,ehi)):
                        v[i]+=inc
    data=[]
    for (a,b,j),(ns,s,p,elo,ehi) in sorted(groups.items()):
        if ns!=b-a+1:continue
        _,sf,pf,_,_=groups[(a,b,-1)]
        assert elo<=ehi
        data.append(dict(lo_N=a,hi_N=b,J=j,shells=ns,slots=s,primes=p,
                    ordinary_PNT_reference_expected_ticks=[elo,ehi],
                    actual_over_ordinary_PNT_outward=decimal_interval((p*SCALE,ehi),(p*SCALE,elo),5),
                    actual_density_over_physical_Wplus_outward=decimal_interval((p*sf,s*pf),(p*sf,s*pf),6),
                    physical_prime_capture_outward=decimal_interval((p,pf),(p,pf),6)))
    obj=dict(scale=SCALE,reference='sum over distinct surviving addresses of 1/ln(m). '
             'Rational outward interval uses the two shell endpoints for each summand. '
             'Closed interval width reflects shell variation and directed rounding.',bands=data,roots=roots())
    (ROOT/'density_and_roots.json').write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')

if __name__=='__main__':run()
