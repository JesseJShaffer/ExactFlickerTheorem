"""Exact Klein four arithmetic, prime root counts and finite-window interpretation controls."""
import json
from math import gcd,isqrt
from pathlib import Path
ROOT=Path(__file__).resolve().parent
UNITS=(1,5,7,11)
CHANNELS={'G_minus1':(-1,{1,5}),'E_minus3':(-3,{1,7}),'H_plus3':(3,{1,11})}
def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
def run():
    product={str(a):[(a*b)%12 for b in UNITS] for a in UNITS}
    assert all(a*a%12==1 for a in UNITS)
    laws={}
    for name,(disc,split) in CHANNELS.items():
        degrees={r:[] for r in UNITS}
        for p in range(7,10001,2):
            if not prime(p):continue
            expected=2 if p%12 in split else 0
            euler=pow(disc%p,(p-1)//2,p)
            assert euler==(1 if expected else p-1)
            if p<500:assert sum((a*a-disc)%p==0 for a in range(p))==expected
            degrees[p%12].append(expected)
        pairs={str(r):[[a,b] for i,a in enumerate(sorted(split)) for b in sorted(split)[i:] if a*b%12==r] for r in sorted(split)}
        laws[name]=dict(discriminant=disc,split_ordinary_rails=sorted(split),ordinary_prime_roots_by_residue=
            {r:{'primes_tested':len(v),'root_count':v[0]} for r,v in degrees.items()},semiprime_pair_table=pairs,
            lower_prime_roots={p:[a for a in range(p) if (a*a-disc)%p==0] for p in (2,3,5)})
    examples=[]
    for n in (12,30,186,2163):
        for m in range(501):
            a=n+m;hits=[]
            for sign in (+1,-1):
                lo,hi=sorted((a*a-sign*n*n,a*a-sign*(n*n+2*n)))
                for k in range(max(1,isqrt(max(0,lo//3))),isqrt(max(0,hi//3))+2):
                    x=sign*(a*a-3*k*k)
                    if n*n<x<(n+1)**2 and gcd(a,k)==1 and gcd(x,6)==1 and prime(x):
                        hits.append(dict(sign=sign,N=n,m=m,k=k,prime=x,rail=x%12))
            if hits:
                examples+=hits;break
        else:raise AssertionError(n)
    assert [v['N'] for v in examples if v['prime']==157]==[12]
    data=dict(multiplication_table=product,unit_order=UNITS,roots_and_semiprime_channels=laws,
        exact_scope_guard_first_indefinite_offset_with_a_prime=examples,
        signed_lane_proof='For a primitive unit norm, a is coprime to 3 and a,k have opposite parity. '
        'Hence a^2-3k^2 is 1 mod 3 and 1 mod 4. Its positive sign is R1, and its negative sign is R11.')
    (ROOT/'four_rail_identities.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':run()
