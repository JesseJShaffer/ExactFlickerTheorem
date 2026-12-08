"""All-rank first-face onset: dynamic distinct primes and pointwise square onset."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import json
import fg_engine as g
from flicker_gate import onset,proper,eps
ROOT=Path(__file__).resolve().parent

def run():
    C=Counter();examples=[]
    bank=g.prime_bank(512)
    for headcut in (1,2,3,5,7,11,13,17):
        head=[p for p in bank if p<=headcut];src=[p for p in bank if p>headcut][:8];q0=src[0]
        for k in range(1,len(src)+1):
            for ps in combinations(src,k):
                b,d,u=onset(ps,q0,head);mx=max(ps);raw=g.ceil_div(mx*mx,d)
                assert b>=mx*mx and u>=1 and d*u==b
                assert all(b%p==0 and p*p<=b for p in ps) and all(u%p for p in head)
                assert all(any(v%p==0 for p in head) for v in range(max(1,raw),u))
                C['all_rank_faces']+=1;C['rank_'+str(k)]+=1
                if len(ps)>1 and d<mx*mx:
                    C['requires_third_cofactor']+=1
                    if u>q0:
                        C['beyond_first_rough_cofactor']+=1
                        if len(examples)<8:examples.append({'head':headcut,'sources':ps,'product':d,'u':u,'onset':b})
                for U in (b-1,b,b+1):
                    a=max(1,U-31);is_on=eps(U,b);actual={d*v for v in range(max(1,raw,g.ceil_div(a,d)),U//d+1) if all(v%p for p in head)}
                    # Direct intersection of square-onset progressions; only width 32, no absolute-address scan.
                    expected=set(range(a,U+1))
                    for p in ps:expected &= proper(p,a,U)
                    expected={x for x in expected if all(x%p for p in head)}
                    assert actual==expected and (not actual or is_on==1)
                    if U==b:assert b in actual
                    C['clipped_faces']+=1
                    for X in (-3,0,7):
                        assert X*is_on==(X if U>=b else 0)
                        assert g.ipow(X,is_on)==(X if U>=b else 1)
                        C['switch_controls']+=1
    return {'counts':dict(C),'examples':examples}
if __name__=='__main__':
    r=run();ROOT.joinpath('results','face_gate.json').write_text(json.dumps(r,sort_keys=True,indent=2)+'\n');print(r)
