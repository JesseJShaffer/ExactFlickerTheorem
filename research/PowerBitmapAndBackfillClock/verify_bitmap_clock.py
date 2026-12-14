"""Independent factor readback for the physical wave, indexed RSC and both hands."""
from collections import Counter
from math import isqrt
from pathlib import Path
import json
import sys

def pulse(d, base, slot):
    """#016 bPulse, at the physical offset."""
    x = base + slot
    assert x >= 1 and d >= 2
    return x // d - (x - 1) // d

def extend_bank(z):
    """#171 extendBankLead on complete prefix stages."""
    lead, bank = 2, [2]
    while lead < z:
        top = min(lead * lead, z)
        bank.extend([x for x in range(lead + 1, top + 1)
                     if all(q * q > x or not pulse(q, lead, x - lead) for q in bank)])
        lead = top
    return bank

def depth(p, base, r):
    j, d = 0, p
    while pulse(d, base, r):
        j, d = j + 1, d * p
    return j

def control_depth(x, p):
    v = 0
    while True:
        u, rem = divmod(x, p)
        if rem:
            return v
        x, v = u, v + 1

def bitmap(A, width):
    reads = strict = changed = squares = bare = frozen_changes = clipped_changes = 0
    sample = []
    for p in (2, 3, 5):
        cap = control_depth(A, p)
        for r in range(1, width + 1):
            wave0 = depth(p, 0, r)
            for t in range(101):
                x = t * A + r
                now = depth(p, t * A, r)
                assert now == control_depth(x, p)
                clipped_changes += int(min(now, cap) != min(wave0, cap))
                reads += 1
                if wave0 < cap:
                    frozen_changes += int(now != wave0)
                    strict += 1
                elif now != wave0:
                    changed += 1
                if min(wave0, cap) >= 2:
                    assert now >= 2
                    squares += 1
                if A == 30 and wave0 >= 2 and t and not pulse(p, 0, t):
                    assert now == 1
                    bare += 1
                if p == 2 and r == 4 and t in (0, 1):
                    u, rem = divmod(x, 4)
                    sample.append(dict(t_wave=t, r_slot=r, x=x, source=p, divisor=4, u_cof=u,
                                       rem=rem, full=now, visible=min(cap, now)))
    assert not frozen_changes and not clipped_changes
    return dict(A=A, slots=[1, width], waves=[0, 100], sources=[2, 3, 5], reads=reads,
                frozen_domain=strict, frozen_changes=frozen_changes, clipped_changes=clipped_changes, forced_square=squares,
                changes_outside_freeze=changed, bare_drop=bare, sample=sample)

def native(x, bank):
    """Full F22 exponent recovery. The residual above the square horizon enters once."""
    base = (x // 30) * 30
    u, factors = x, {}
    for p in bank:
        if p * p > x:
            break
        e = depth(p, base, x - base)
        if e:
            factors[p] = e
            for _ in range(e):
                u //= p
    if u > 1:
        assert u * u > x and u not in factors
        factors[u] = 1
    return factors

def readback(x):
    """Independent increasing-divisor peeling on the changing quotient."""
    hits, d = Counter(), 2
    while d * d <= x:
        v, rem = divmod(x, d)
        if rem:
            d += 1
        else:
            hits[d] += 1
            x = v
    if x > 1:
        hits[x] += 1
    return dict(hits)

def extra(z, i, x):
    if not i:
        return z < x
    return any(pulse(d, 0, x) and extra(z, i - 1, x // d) for d in range(z + 1, isqrt(x) + 1))

def clock(f):
    k = j = ell = s = B = 0
    for e in f.values():
        c = min(e % 2, e // 2)
        b = e // 2 - c
        k += e % 2 - c
        j += int(b > 0)
        ell += c
        s += int(b > 0) * c
        B += b
    return [k + j + ell - s, k + 2 * B + 3 * ell, k, j, ell, s, B]

def main():
    assert __debug__
    waves = [bitmap(a, w) for a, w in [(30, 29), (900, 899), (720, 719), (27000, 125)]]
    assert [[e["full"] for e in a["sample"]] for a in waves] == [[2, 1], [2, 3], [2, 2], [2, 2]]
    limit = 10000
    bank = extend_bank(isqrt(limit))
    factors = {x: native(x, bank) for x in range(1, limit + 1)}
    charts = {x: clock(f) for x, f in factors.items()}
    pairs = overlaps = 0
    quadrants = Counter()
    marks, factorials = [1], [1]
    for i, p in enumerate(bank, 1):
        marks.append(marks[-1] * p)
        factorials.append(factorials[-1] * i)
    for x, f in factors.items():
        assert f == readback(x)
        w, v, k, j, ell, s, B = charts[x]
        assert (w, v) == (len(f), sum(f.values()))
        assert (v == w == 1) == (list(f.values()) == [1])
        assert (k, j, ell, s, B) == (
            sum(e == 1 for e in f.values()), sum(e == 2 or e >= 4 for e in f.values()),
            sum(e >= 3 and e % 2 == 1 for e in f.values()),
            sum(e >= 5 and e % 2 == 1 for e in f.values()),
            sum((e - 3) // 2 if e >= 3 and e % 2 else e // 2 for e in f.values()))
        repeat = sum(e >= 2 for e in f.values())
        assert repeat == j + ell - s and repeat <= v - w and marks[w] <= x
        sp = sum(m <= isqrt(x) for m in marks) - 1
        sf = sum(m <= isqrt(x) for m in factorials) - 1
        assert repeat <= sp < sf
        for d in range(1, isqrt(x) + 1):
            u, rem = divmod(x, d)
            if rem:
                continue
            common = len(factors[d].keys() & factors[u].keys())
            assert charts[d][0] + charts[u][0] == w + common
            assert charts[d][1] + charts[u][1] == v
            pairs += 1
            overlaps += int(common > 0)
    for E in (30, 210, 720, 900, 2310, 10000):
        for x in range(2, E // 2 + 1):
            if factors[x].keys() & factors[E].keys():
                continue
            y = E - x
            assert not factors[x].keys() & factors[y].keys()
            arms = tuple(charts[a][1] == 1 for a in (x, y))
            assert arms == tuple(list(readback(a).values()) == [1] for a in (x, y))
            quadrants[{(True, True): "PA_PA", (True, False): "A_miss",
                       (False, True): "mirror_miss", (False, False): "CC"}[arms]] += 1
    layers, example = {}, {}
    for order in (2, 3, 4):
        counts = Counter()
        for z in range(1, 101):
            lo = hi = 1
            for i in range(order):
                hi *= z + 1
                if i:
                    lo *= z
            head = [p for p in bank if p <= z]
            cells = {i: set() for i in range(1, order)}
            survivors = set()
            for x in range(lo + 1, min(hi, limit + 1)):
                if not all(not pulse(p, lo, x - lo) for p in head):
                    continue
                level = next(i for i in range(1, order) if not extra(z, i, x))
                assert extra(z, level - 1, x)
                f = factors[x]
                w, v = charts[x][:2]
                assert min(f) > z and 1 <= w <= v == level < order
                if v >= 2:
                    assert all(p < hi // (z + 1) and x // p < hi // (z + 1) for p in f)
                counts[f"depth_{v}_distinct_{w}"] += 1
                survivors.add(x)
                cells[level].add(x)
            assert survivors == {x for x in range(lo + 1, min(hi, limit + 1)) if min(factors[x]) > z}
            if z == 2:
                example[order] = {i: sorted(cell) for i, cell in cells.items()}
            for i in range(order - 1, 1, -1):
                assert cells[i] <= survivors
                survivors -= cells[i]
            assert survivors == cells[1]
        layers[order] = counts
    receipt = dict(all_checks_ok=True, mismatches=0, EFT_OFF=waves[0], EFT_ON=waves[1:],
                   domain=dict(n=[1, limit], z=[1, 100], k=[2, 3, 4]), layers=layers, z2=example,
                   clock_samples={x: charts[x] for x in (1, 4, 9, 27, 30, 34, 45, 72, 360, 904, 10000)},
                   overlaps=overlaps, quadrants=quadrants, native_operator_receipts={
                       "visibleDepth_wave_invariant": sum(a["reads"] for a in waves),
                       "padicVal_wave_freeze_of_lt": sum(a["frozen_domain"] for a in waves),
                       "static_squareful_mu_zero_bitmap": sum(a["forced_square"] for a in waves),
                       "pulseLayer_eq": sum(sum(c.values()) for c in layers.values()),
                       "clock_indexed": limit, "clock_hyperbola": pairs, "clock_mirror": sum(quadrants.values())})
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("receipt_bitmap_clock.json")
    out.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
