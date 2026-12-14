"""Post-seal independent pricing of the disjoint physical cells in gt/receipt.json."""
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

def ceil_nonnegative(value):
    return max(0, -(-value.numerator // value.denominator))

def finite_prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))

def controls(data):
    result={}
    for E, record in sorted(((int(k), v) for k,v in data['goldbach'].items())):
        bank={}
        for cell in record['physical_head_rail_seam_cells']:
            key=(cell['head'], cell['side'], *cell['rails'])
            assert key not in bank
            assert (key[2]+key[3])%12==E%12
            # Both are lower prices for exactly the same cell.
            bank[key]=(Fraction(cell['P5'],9), Fraction(cell['P7'],16), cell['W'])
        cells=sorted({key[1:] for key in bank})
        def rows(h):
            return [bank.get((h,*c),(Fraction(0),Fraction(0),0)) for c in cells]
        def price(values):
            raw5=sum(x for x,y,w in values);raw7=sum(y for x,y,w in values)
            assert all(max(ceil_nonnegative(x),ceil_nonnegative(y))<=w for x,y,w in values)
            rounded5=sum(ceil_nonnegative(x) for x,y,w in values)
            rounded7=sum(ceil_nonnegative(y) for x,y,w in values)
            mix=sum(max(ceil_nonnegative(x),ceil_nonnegative(y)) for x,y,w in values)
            purebest=max(ceil_nonnegative(raw5),ceil_nonnegative(raw7))
            chosen_once=ceil_nonnegative(sum(max(x,y) for x,y,w in values))
            clipped_once=ceil_nonnegative(sum(max(0,x,y) for x,y,w in values))
            assert purebest<=chosen_once<=clipped_once<=mix
            return {'pooled5':str(raw5),'pooled7':str(raw7),'pooled_best':purebest,
                    'cellwise5':rounded5,'cellwise7':rounded7,'chosen_then_ceil':chosen_once,
                    'chosen_clipped_then_ceil':clipped_once,'cellwise_ceil_max':mix,
                    'winner_count':sum(w for x,y,w in values),
                    'ray_switch_gain':mix-max(rounded5,rounded7),'over_pooled':mix-purebest}
        heads={h:price(rows(h)) for h in (23,29)}
        annulus=[tuple(a-b for a,b in zip(v,w)) for v,w in zip(rows(23),rows(29))]
        nested=price(annulus)['cellwise_ceil_max']+heads[29]['cellwise_ceil_max']
        # Every physical winner removed by the head has a small prime arm.
        # At these E, only the lower arm can be <=29. Enumerate it directly.
        exc=[p for p in range(3,30,2) if finite_prime(p) and finite_prime(E-p)]
        assert heads[29]['winner_count']+len(exc)==record['omc'][5]
        result[E]={'heads':heads,'annulus':price(annulus),'nested_floor_h23':nested,
                   'small_prime_arm_winners':exc,'full_floor_with_headers':nested+len(exc)}
    return result

if __name__=='__main__':
    print(json.dumps(controls(json.loads((ROOT/'gt/receipt.json').read_text())),indent=2))
