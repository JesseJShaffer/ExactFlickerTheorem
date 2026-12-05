"""Count all 30 hard-wave prime windows using small primes and floor recurrences only."""
from functools import lru_cache
from math import isqrt
from pathlib import Path
from bisect import bisect_right
import json
from common_phase import BANKS, N,L,U,PS,tick, eighth
HERE=Path(__file__).resolve().parent
def cubert(n):
    lo,hi=0,1
    while hi**3<=n: hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if m**3<=n: lo=m
        else: hi=m
    return lo

@lru_cache(None)
def rough(n,a):
    if n<=1 or a==0: return n
    if PS[a-1]>=n: return 1
    return rough(n,a-1)-rough(n//PS[a-1],a-1)

def window(A,B):
    R=cubert(B)
    assert A>R and A<=B
    a=bisect_right(PS,R)
    head=rough(B,a)-rough(A-1,a)
    last=sum(rough(B//p,a)-rough((max(A,p*p)-1)//p,a) for p in PS[a:bisect_right(PS,isqrt(B))])
    assert head>=last
    return [A,B,R,head,last,head-last]
def main():
    T=eighth(N**9)
    rows={j:window(max(T,L//j)+1,U//j) for j in range(31,61)}
    def weighted(bank):
        lower=upper=0
        for j,(lo,hi,r,k,debit,count) in rows.items():
            w=bank(j)
            bounds=(tick(lo)*count,(tick(hi)+1)*count)
            lower+=min(w*x for x in bounds)
            upper+=max(w*x for x in bounds)
        return [lower,upper]
    actual=json.loads((HERE/'wall.json').read_text())['results']
    scores={name:weighted(bank) for name,bank in BANKS.items()}
    for name,(lo,hi) in scores.items():
        s=actual[name]['both']
        assert lo<=s['actual'][0]<=s['actual'][1]<=hi
        assert hi==s['upper_through_four_lower_through_three']
    out={'N':N,'j':[31,60],'period_units':'log(2)/(256*20)',
         'window_fields':['first','last','floor_cuberoot','rough_candidates','disjoint_proper_owner_debit','prime_count'],
         'window_rows':rows,'wave_enclosure':scores,'prime_input_bound':isqrt(U//31),
         'occupancy_inputs':'only prime basis up to the square root of the largest quotient and integer floor endpoints'}
    (HERE/'cube_windows.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
