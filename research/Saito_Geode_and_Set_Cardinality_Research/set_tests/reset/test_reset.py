from argparse import ArgumentParser
from fractions import Fraction
from itertools import islice
from math import gcd, prod
from pathlib import Path
import json
from primorial import Reset, group_count, prime_stream, schedule

HERE=Path(__file__).resolve().parent

def replay():
    head=list(islice(prime_stream(),57))
    assert head[-3:]==[257,263,269]
    w=prod(head[:56])
    r,nxt=schedule(w**500)
    assert list(r.primes)==head[:56] and nxt==269
    prev,p=schedule(w**500-1)
    assert prev.primes[-1]==257 and p==263
    group=next(g for g in r.groups if g%263==0)
    legacy_phi=prod(p-1 for p in head[:55] if group%p==0)
    new_phi=r.group_totients[r.groups.index(group)]
    assert new_phi==262*legacy_phi
    cards=r.period_class_counts()
    assert sum(r.jumps[g]*count for g,count in cards.items())==0
    for k in [1,2,3,4,5]:
        for ng in range(1,k+1):
            b=Reset(head[:k],ng)
            c=b.period_class_counts()
            assert c=={g:sum(gcd(j,b.period)==g for j in range(1,b.period+1)) for g in b.jumps}
            assert sum(b.jump(j) for j in range(1,b.period+1))==0
    assert all(group_count(k)==v for k,v in [(4,1),(54,1),(55,2),(8103,2),(8104,3)])
    empty,first=schedule(2**500-1)
    assert empty is None and first==2 and schedule(2**500)[0].primes==(2,)
    a=Reset([2,3,5],3)
    return {'threshold':'N=(263#)^500','N_bits':(w**500).bit_length(),'head_size':len(r.primes),'next_owner':nxt,
            'previous_stage_largest_prime':prev.primes[-1],'full_period_mass':0,
            '263_group_true_phi_divided_by_legacy_phi':new_phi//legacy_phi,
            'arbitrary_three_group_clock':str(a.jump(2)),'legacy_fixed_scale_clock':str(Fraction(-20//3,20)),
            'period_class_cardinalities':{str(g):count for g,count in cards.items()}}
if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--output',type=Path)
    a=p.parse_args()
    out=json.dumps(replay(),indent=2)+'\n'
    if a.output:a.output.write_text(out)
    else: assert out==(HERE/'reset_receipt.json').read_text()
    print("Input-derived primorial, rational clocks and period fibers passed.")
