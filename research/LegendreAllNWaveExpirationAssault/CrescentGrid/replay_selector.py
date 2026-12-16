"""Evaluate both winner filters before looking at the factorization of any row."""
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt
import json
from replay_crescent import physical, cube_root, frozen, pulse, interval


def step(n, ops):
    low, high = n*n, n*n+2*n
    b, z = cube_root(n), cube_root(high)
    bank = frozen(b)
    def clear(t):
        return all(not pulse(p, t) for p in bank)
    lower = [p for p in range(b+1, z+1) if clear(p)]
    assert lower == [p for p in frozen(z) if p>b]
    A = physical(n, ops)
    D = defaultdict(lambda: 1)
    for p in lower:
        for u in range(low//p+1, high//p+1):
            x = p*u
            if x not in A:
                continue
            D[x] *= p
            for j in range(1, 5):
                if not pulse(p, u):
                    break
                D[x] *= p
                u //= p
    events = Counter()
    won, digits = {}, {}
    rows = defaultdict(list)
    for d in range(z+1, n+1):
        if not clear(d) or isqrt(d)**2 == d:
            continue
        # d below (b+1)^3. A split has exactly two distinct factors.
        p = next((a for a in lower if a*a<=d and pulse(a,d)), None)
        if p:
            q = d//p
            assert p<q<=z and q in lower
            digits[d] = {p,q}
        for u in range(low//d+1, high//d+1):
            if not clear(u):
                continue
            x = d*u
            assert x in A
            rows[x].append(d)
            y = (u-d)//2
            assert 2*interval(y, u-y)+d == x
            assert y < interval(0, d)
            events["gross"] += 1
            # Full lower product and the cubic gate work on all columns.
            lead = D[x]*d*d <= high
            assert lead == (D[x]*d <= u)
            bundle = bool(p) and all(r>=q or r==p or not pulse(r,u) for r in lower)
            if p:
                assert not lead
                events["bundles"] += 1
                if bundle:
                    events["first_bundles"] += 1
                    events["repeat_allowed"] += pulse(p,u)
            if lead:
                events["quadratic"] += 1
                events["diagonal"] += D[x]*d == u
                events["terminal"] += D[x] == 1
            assert not (lead and bundle)
            if lead or bundle:
                assert x not in won
                won[x] = d
    refs = Counter()
    for x,(unit,residual,g,sq) in A.items():
        assert len(rows[x]) == g-sq
        net = [d for d in rows[x] if D[x]<=z or pulse(d,D[x])]
        assert len(net)==g-sq-residual
        assert won.get(x) == min(net,default=None)
        for d,e in combinations(net,2):
            shared = digits.get(d,{d}) & digits.get(e,{e})
            assert len(shared) <= 1
            a = next(iter(shared),1)
            r = x*a//(d*e)
            assert r>a and r>b and pulse(a,d) and pulse(a,e)
            assert (x//d-d)-(x//e-e) == ((e-d)//a)*(r+a)
            assert (x//d-d)-(x//e-e) >= 2*(b+2)
            ops["radius_spacing"] += 1
        refs["net"] += len(net)
        refs["projected"] += int(bool(net))
        refs["supply"] += unit
    assert refs["projected"] == events["first_bundles"]+events["quadratic"]
    ops["selector_addresses"] += len(A)
    return dict(n=n, b=b, z=z, filters=events, reference=refs,
                margin=refs["supply"]-len(won))


if __name__ == "__main__":
    assert __debug__
    ops = Counter()
    cases = [step(n,ops) for n in (*range(8, 501),1326,2310,10000,30030,510510)]
    print(json.dumps(dict(all_checks_ok=True,cases=cases,native_operator_receipts=ops),
                     sort_keys=True,separators=(",",":")))
