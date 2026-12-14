"""Nested partial cofactor banks. Advance only a proven-inconclusive bound."""
from bisect import bisect_right
from math import isqrt
from probe_native_wave_turnover import pulse


def step_test(W, data, rows, bank, counts):
    _, q, z = data[:3]
    hi = rows[-1]["interval"][1]-1
    # A cofactor in the upper bank is strictly above z. Filtering an extra
    # prime only removes candidates. The lower part of this list cancels.
    pred = [r for r in rows if not r["ON"]]
    path = []
    for y in bank:
        if y < q:
            continue
        if y > z or not pred:
            break
        prefix = bank[:bisect_right(bank,y)]
        rank = [0]
        for u in range(1,hi//(z+1)+1):
            rank.append(rank[-1] + all(not pulse(p,u) for p in prefix))
        pending, witness = [], None
        for r in pred:
            left, right = r["interval"]
            U = right-1
            lo, end = bisect_right(bank,z), bisect_right(bank,isqrt(U))
            debit = sum(rank[U//p]-rank[max(p,(left-1)//p)] for p in bank[lo:end])
            assert r["late_P2"] <= debit <= r["late_unit_cap"]
            floor = r["selected"]+r["extraHits"]-r["early_hits"]-debit
            if floor <= 0:
                pending.append(r)
            elif not witness:
                witness = dict(t=r["t"], certified_floor=floor, cap=debit)
        counts["partial_cofactor_caps"] += len(pred)
        path.append(dict(through=y,checked=len(pred),unresolved=len(pending),
                         first=pending[0]["t"] if pending else None,
                         first_squareless=next((r["t"] for r in pending if r["between_squares"]),None),
                         new_example=witness))
        pred = pending
    assert all(r["exact"] == 0 for r in pred)
    return path
