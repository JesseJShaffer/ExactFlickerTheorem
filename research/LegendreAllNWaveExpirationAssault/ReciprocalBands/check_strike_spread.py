"""Compare first-owner changes with and without the same-address product.

Small heads here exercise the algebra. The large-head premise of the uniform
theorem is deliberately checked separately and never assumed in the sample.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import isqrt, prod
from pathlib import Path

from signed_shell import collect, frozen, pulse, registers, cube_root
from phase_transport_replay import gain, enc


def physical(n, head, W):
    y, z = isqrt(n), cube_root(n*n+2*n)
    ps = frozen(n)
    assert prod(p for p in ps if p <= head) == W
    cuts = [p for p in ps if head < p <= y]
    rows = {}
    start = Counter()
    debits = [Counter(), Counter()]
    prime_count = 0
    examples = {}
    for x, rem, f in collect(n, ps, pulse):
        p = min(f)
        if p <= head:
            continue
        indexes = registers(f)
        S = sum(y < a <= z for a in f)
        T = sum(z < a <= n for a in f)
        off = 1-S-T
        on = (1-S)*(1-T)
        assert on == off+S*T and on <= 1
        if p > y:
            assert on == int(x==p)
            prime_count += on
        start.update(dict(width=1,cross=S*T,off=off,on=on))
        debits[0][p] += off
        debits[1][p] += on
        rows[x] = off, on, p
        if p in cuts and p not in examples:
            examples[p] = dict(x=x, W=W, wave_slot=divmod(x,W),strike=p,u=x//p,
                               rem=x%p,residual=rem,registers=indexes,
                               factors=list(f.items()),S=S,T=T)
    # Independent columns in increasing prime order. Once a placement is owned
    # it cannot be charged by any subsequent clock. The pulse checks the lift.
    survivors = set(rows)
    G = gain(ps,head)
    totals = [start['off'],start['on']]
    steps = [[],[]]
    traces = {}
    H = 2*n
    for p in cuts:
        a = n*n//p
        b = (n*n+H)//p
        strikes = [p*u for u in range(a+1,b+1) if p*u in survivors]
        assert all(rows[x][2]==p and pulse(p,x) for x in strikes)
        for k in (0,1):
            amount = sum(rows[x][k] for x in strikes)
            assert amount == debits[k][p]
            if n <= 2310:
                assert p*amount-totals[k] == sum((p*pulse(p,x)-1)*rows[x][k] for x in survivors)
            new = totals[k]-amount
            D = G*(p*amount-totals[k])/(p-1)
            drop = G*max(0,totals[k])-G*p/(p-1)*max(0,new)
            heavy = totals[k]>0 and 100*p*D > H
            assert D == G*totals[k]-G*p/(p-1)*new
            assert drop <= G*len(strikes)
            assert drop <= (D if totals[k]>0 else 0)
            steps[k].append((p,D,drop,heavy))
            if k==1 and heavy and p in examples and not traces:
                traces.update(examples[p],change=enc(D),weight=enc(G),strikes=len(strikes),
                              signed_fibre=amount,before=totals[k],after=new)
            totals[k] = new
        survivors.difference_update(strikes)
        G *= Q(p,p-1)
    assert all(rows[x][2]>y for x in survivors)
    assert G == gain(ps,y) and totals[1] == prime_count
    def result(k):
        heavy = [p for p,_,_,bad in steps[k] if bad]
        full = sum((D for _,D,_,_ in steps[k]), Q())
        loss = sum((d for _,_,d,_ in steps[k]), Q())
        raw = start[['off','on'][k]]
        assert full == gain(ps,head)*raw-G*totals[k]
        assert loss == gain(ps,head)*max(0,raw)-G*max(0,totals[k])
        excess = sum((max(Q(),d-Q(H,100*p)) for p,_,d,_ in steps[k]),Q())
        weight = sum((Q(1,p) for p in cuts),Q())
        assert loss <= H*weight/100 + excess
        assert excess == sum((max(Q(),d-Q(H,100*p)) for p,_,d,h in steps[k] if h),Q())
        return dict(excess=enc(excess/H),heavy=heavy,reciprocal=enc(sum((Q(1,p) for p in heavy),Q())),
                    terminal=totals[k],signed=enc(full/H),clipped=enc(loss/H),
                    positive=enc(sum((max(Q(),d) for _,_,d,_ in steps[k]),Q())/H))
    return dict(n=n,head=head,cut=y,z=z,columns=len(cuts),start=start,primes=prime_count,
                scale_premise=n.bit_length()-1>=4000000000,EFT_OFF=result(0),
                EFT_ON=result(1),example=traces)


if __name__ == '__main__':
    assert __debug__
    cases = [physical(*args) for args in [(210,5,30),(2310,7,210),(10007,11,2310),
                                        (30030,13,30030),(100003,13,30030),(510510,17,510510)]]
    print(json.dumps(dict(cases=cases,all_checks_ok=True,
          native_operator_receipts={'head_change_exact':sum(c['columns'] for c in cases),
                                    'indexed_placement':sum(c['start']['width'] for c in cases)},
          operator_provenance={'physical':'#171 and #088 collect, #026 registers, signedChange via first label, independent ordered column deletion and direct wOrthZ through N=2310',
                               'EFT_OFF':'late debit columns without mixCredit',
                               'EFT_ON':'bandValue with mixCredit, positiveHead after summing, heavyStrike at each actual predecessor'},
          script_sha256=sha256(Path(__file__).read_bytes()).hexdigest()),indent=2,sort_keys=True))
