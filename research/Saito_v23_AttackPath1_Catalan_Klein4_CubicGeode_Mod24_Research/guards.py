"""Independent arithmetic mutants and left/right quotient reconstruction."""
from fractions import Fraction
from math import comb,gcd,isqrt,prod
from pathlib import Path
import json
from intake import ROOT,check

def bank(n):
    return [p for p in range(2,n+1) if all(p%q for q in range(2,isqrt(p)+1))]
def is_complete(primes,u):
    return primes==bank(isqrt(u))
def gd(d,r):
    t=comb(d+1,2)
    return sum((-1)**i*(t if i<d-1 else t-1 if i==d-1 else t-d)*comb(r,i) for i in range(d+1))
def g2(a,b):
    r=a+b
    return 9*sum((-1)**i*comb(r,i) for i in range(6))+comb(a,2)*comb(b,2)*(r-5)
def carrier(x,W,q):
    w,s=divmod(x,W);u,r=divmod(x,q)
    assert W*w+s==u*q+r==x and s<W and r<q
    return dict(x=x,W=W,q=q,t_wave=w,r_slot=s,u_cof=u,rem=r)
def run():
    check()
    assert is_complete([2,3,5,7],49) and not is_complete([2,3,5],49) and not is_complete([2,3,5,11],49)
    assert gcd(13,210)==1 and gcd(120+13,210)==7
    assert divmod(719,720)==(0,719) and divmod(720,720)==(1,0)
    assert all(g2(i,j)<=9*int(i==j==0) for i in range(65) for j in range(65))
    assert all(g2(i,j)+int((i,j)==(2,2))==9*int(i==j==0) for i in range(4) for j in range(4))
    assert g2(3,3)==0 and 9*gd(5,6)//15+9==9
    assert 21*1+gd(6,5)==22 and Fraction(gd(4,3),10)>0
    for k in range(38):
        for b in range(28):
            if b<21:assert (21*k+b)//21==k
            assert -((b-28*k)//28)==k
    assert (21*3+21)//21!=3 and -((28-28*3)//28)!=3
    # Test all three symbols through a separate primality bank and explicit square sets.
    tests=0
    for p in bank(997):
        if p<5:continue
        squares={x*x%p for x in range(1,p)}
        for D,split in ((-1,{1,5}),(-3,{1,7}),(3,{1,11})):
            assert ((D%p in squares)==(p%12 in split));tests+=1
    for v in range(256):
        assert v.bit_count()<5 or any(v&(3<<(2*i))==3<<(2*i) for i in range(4))
    assert 9*9%24==9 and {a*a%24 for a in range(24) if gcd(a,6)==1}=={1}
    rank=json.loads((ROOT/'w2_rank/rank_horizon.json').read_bytes())
    carbs=[]
    for row in rank['all_rank8_slots']:
        x=row['m'];c=[carrier(x,30030,p) for p in row['distinct_sources']]
        assert all(k['rem']==0 and k['q']<=isqrt(x) for k in c)
        carbs.append(dict(N=row['N'],m=x,carriers=c))
    out=dict(evidence_class='INDEPENDENT_EXACT_MUTATION_AND_WITNESS_AUDIT',bank_49_incomplete_rejected=True,
      anchor_slot_witness=carrier(133,210,7),anchor_at_720_checked=True,G2_trap_valid=0,G2_wrong_base=9,
      D_minus_U4_unsound_at_rank3=True,interior_occupancy_masks=256,primitive_norm_symbol_tests=tests,
      every_rank8_address_source_carriers=carbs)
    (ROOT/'GUARD_RECEIPT.json').write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')
    print('Independent arithmetic, wrong-base, rounding, square and carrier checks passed.')
if __name__=='__main__':run()
