"""Prospective wide bounds, independent of the trial-division control."""
from bisect import bisect_right
from math import isqrt, prod
from probe_native_wave_turnover import inverse_step, prefix, pulse, unit_slots


def root3(n):
    lo, hi = 0, n + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    return lo


def early_grid(W, last, z, slots, q, bank, counts):
    """#163/#166. Only the born clocks q..z act on physical rows."""
    marked, hit = [0] * (last+1), [0] * (last+1)
    sq = [0] * (last+1)
    slot_id = {r: 1 << i for i, r in enumerate(slots)}
    for a in range(1, isqrt((last+1)*W-1)+1):
        t, r = divmod(a*a, W)
        sq[t] |= slot_id.get(r, 0)
    for p in bank:
        if p < q:
            continue
        if p > z:
            break
        inv = inverse_step(W, p, p)
        for r, bit in slot_id.items():
            phase = (-r * inv) % p
            lo = max(1, (p*p-r+W-1)//W)
            start = lo + (phase-lo) % p
            for t in range(start, last+1, p):
                if sq[t] & bit:
                    continue
                x = t*W+r
                u, rem = divmod(x, p)
                assert rem == 0 and p <= u and pulse(p, r+W*(t % p))
                assert x % (p*p) == p*(u % p) and (x+1)//(p+1) < u
                marked[t] |= bit
                hit[t] += 1
    counts["early_owner_grid_shear"] += sum(hit)
    counts["clock_columns"] += len(slots)
    return marked, hit, sq


def terminal_prefix(W, last, z, bank, head, counts):
    """F34 by LPF. Rank the cofactor bank once. No late clock touches the target."""
    upper = (last+1)*W-1
    V = upper//(z+1)
    assert upper < (z+1)*(z+1)*(z+1) and bank[-1] >= max(V, isqrt(upper))
    rank, unit = [0], [0]
    for u in range(1, V+1):
        rank.append(bisect_right(bank, u))
        unit.append(unit[-1] + all(not pulse(p, u) for p in head))
    on, coarse = [0]*(last+1), [0]*(last+1)
    for p in bank:
        if p <= z:
            continue
        if p*p > upper:
            break
        rp, up = rank[p], unit[p]
        for t in range(p*p//W, last+1):
            v = ((t+1)*W-1)//p
            on[t] += rank[v] - rp
            coarse[t] += unit[v] - up
        counts["transposed_pincer_axes"] += last+1-p*p//W
    return on, coarse


def prepare(W, last, bank, counts):
    z = root3((last+1)*W-1)
    head, q = prefix(W, bank)
    slots = unit_slots(W, head)
    assert z >= q-1
    masks = early_grid(W, last, z, slots, q, bank, counts)
    ranks = terminal_prefix(W, last, z, bank, head, counts)
    # Upgrade the eligible source rung while keeping the physical W column.
    i = bisect_right(bank, z)
    ladder = [prod(bank[i:i+2*k]) for k in range(3)]
    assert len(bank[i:i+4]) == 4
    return slots, q, z, masks, ranks, ladder


def certificate(W, t, h, data, bank, counts):
    slots, q, z, (marked, hit, sq), (rank, unit), ladder = data
    L, U = t*W, (t+h)*W-1
    assert h <= q
    cols = len(slots)
    full = (1 << cols)-1
    ts = range(t,t+h)
    opened = [full ^ (marked[j] | sq[j]) for j in ts]
    size = h*cols-sum(sq[j].bit_count() for j in ts)
    raw = sum(hit[j] for j in ts)
    occupied = sum(marked[j].bit_count() for j in ts)
    extra = raw-occupied
    assert extra >= 0 and size-occupied == sum(a.bit_count() for a in opened)
    # OFF gives every late source an independent clipped odd spacing cap.
    # For p > hW/2 this is one. Positions before p*p may only reduce it.
    lo, hi = bisect_right(bank, z), bisect_right(bank, isqrt(U))
    late = max(0, hi-lo)
    for p in bank[lo:bisect_right(bank, min(isqrt(U), (U-L)//2))]:
        late += min(cols-1, (U-L)//(2*p))
    # Disjoint contributors. If all surviving nonsquares in a column died,
    # each would cost two distinct primes strictly above z.
    forced = dual = 0
    if L < ladder[1] or (h == 2 and L*(L+W) < ladder[2]):
        for i, r in enumerate(slots):
            xs = [j*W+r for j, mask in zip(ts, opened) if mask & (1 << i)]
            if xs and prod(xs) < ladder[len(xs)]:
                forced += 1
                dual += int(len(xs) == 2 and min(xs) >= ladder[1])
    counts["upgraded_column_korial_birth"] += cols
    counts["simultaneous_dead_demand"] += 1
    # Cumulative rank counts subtract at exactly tW-1, no per-p rounding allowance.
    folded = rank[t+h-1] - rank[t-1]
    rough = unit[t+h-1] - unit[t-1]
    gap = isqrt(L-1) == isqrt(U)
    assert folded <= rough and folded <= late
    exact = size+extra-raw-folded
    assert 0 <= forced <= exact
    return dict(t=t, h=h, interval=[L,U+1], between_squares=gap,
                selected=size, early_hits=raw, extraHits=extra, late_independent_cap=late,
                late_unit_cap=rough, late_P2=folded, OFF=size-raw-late,
                collision_only=size+extra-raw-late, korial_floor=forced,
                two_row_only_columns=dual, wheel_floor=size+extra-raw-rough,
                ON=max(forced, size+extra-raw-min(rough, late)), exact=exact)
