"""Independent finite arithmetic controls for both Lean receiver statements."""
from fractions import Fraction as F
from itertools import product
from math import gcd,isqrt
import json
from pathlib import Path

def factors(n):
    for d in range(2,isqrt(n)+1):
        if n%d==0:return d
    return n

def wave_checks():
    lpf=[factors(n) for n in range(1,7001)]
    def smallest(x):return lpf[x-1]
    def prime(x):return x>=2 and smallest(x)==x
    cases=0
    cubic_cases=0
    for n in range(2,81):
        lower,upper=n*n+1,(n+1)*(n+1)
        for a in {lower,lower+1,n*(n+1),upper-1}:
            for L in {0,1,min(n//3,upper-a),min(n,upper-a),upper-a}:
                for h in {0,min(2,L),min(7,L),L}:
                    U=[v for v in range(a,a+L) if v<smallest(v)**2 or L<smallest(v)]
                    owners=[smallest(v) for v in U if not prime(v)]
                    bank=set()
                    for q in range(L+1,n+1):
                        if not prime(q):continue
                        u=(a+q-1)//q
                        if u*q<a+L and (u==1 or smallest(u)>h):bank.add(q)
                    assert len(owners)==len(set(owners)) and set(owners)<=bank
                    P=sum(prime(x) for x in range(a,a+L))
                    assert len(U) <= P+len(bank)
                    if h==L and (L+1)**3>=(n+1)**2:
                        assert len(U)==P+len(bank)
                        cubic_cases+=1
                    for dr,dc in [(F(-2,3),F(2,3)),(F(1,4),F(-3,5)),(F(),F())]:
                        r,c=len(U)-dr,len(bank)-dc
                        m=(r-c-abs(dr)-abs(dc))//1
                        assert m<=P
                    cases+=1
    return cases,cubic_cases

def rayleigh_checks():
    tests=0
    for d1,d2 in product(range(1,4),repeat=2):
        for r1,r2,off in product(range(-2,3),repeat=3):
            for a,b in product(range(-2,3),repeat=2):
                D=d1*a*a+d2*b*b
                R=r1*a*a+2*off*a*b+r2*b*b
                rho=F(3,4)
                if abs(R)<=rho*D:
                    assert (1-rho)*D<=D+R
                    for scale in [F(1,9),F(3,2)]:
                        assert abs(scale*R)<=rho*scale*D
                    tests+=1
    assert F(3,2)!=1-F(1,2)
    return tests

def main():
    cases,cubic=wave_checks()
    out={'wave_frames':cases,'full_head_cubic_rank_exact_controls':cubic,'rational_rayleigh_vectors_satisfying_price':rayleigh_checks(),
         'direct_build':'requires pinned Lean 4.36.0 project','zero_width_and_endpoints_tested':True}
    path=Path(__file__).with_name('receiver_controls.json')
    path.write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print(out)
if __name__=='__main__':main()
