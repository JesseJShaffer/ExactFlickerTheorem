"""Integer-only cross-check of the Peg Board statements on physical addresses."""
from bisect import bisect_right
from collections import Counter
import json
from math import isqrt, prod
from pathlib import Path
import re

TOP = 100000
W = 210
SCALE = 10_000_000_000_000_000
UP, DOWN = (1, 6, 70), (2, 3, 5, 7, 210)
WEIGHTS = [(d, 1) for d in UP] + [(d, -1) for d in DOWN]


def pulse(d, x):
    return x // d - (x - 1) // d


def square_bank(limit):
    """#171 extendBankLead on the successive frozen square horizons."""
    bank, end = [2], 2
    while end < limit:
        stop = min(end * end, limit)
        active = [p for p in bank if p * p <= stop]
        for x in range(end + 1, stop + 1):
            if not any(p * p <= x and pulse(p, x) for p in active):
                bank.append(x)
        end = stop
    return bank


def flicker(t, r, bank):
    """A column at r on the W ruler, with all source orders retained."""
    x = W * t + r
    u, sources = x, {}
    for p in bank:
        if p * p > u:
            break
        if not pulse(p, u):
            continue
        d, e = p, 0
        while pulse(d, x):
            assert d * (x // d) == x
            e += 1
            u //= p
            d *= p
        sources[p] = e
    if u > 1:
        assert u not in sources
        sources[u] = 1
    return sources


def clock(sources):
    """PrimeExDefinitions and #026 readouts in k,j,ell,s,B order."""
    k = j = ell = shared = amp = 0
    for e in sources.values():
        cb = min(e % 2, e // 2)
        sq = e // 2 - cb
        k += e % 2 - cb
        j += int(sq > 0)
        ell += cb
        shared += int(sq > 0) * cb
        amp += sq
    registers = [k, j, ell, shared, amp]
    a, b = k + j + ell - shared, k + 2 * amp + 3 * ell
    assert (a, b) == (len(sources), sum(sources.values()))
    return a, b, registers


def independent_check(n, sources, counts):
    """Reconstruct support from the divisor-pair involution, without a prime table."""
    small = [d for d in range(1, isqrt(n) + 1) if d * (n // d) == n]
    card = 2 * len(small) - int(small[-1] * small[-1] == n)
    assert card == prod(e + 1 for e in sources.values())
    assert prod(p for p, e in sources.items() for _ in range(e)) == n
    if n > 1:
        lead = small[1] if len(small) > 1 else n
        assert counts[n // lead] + 1 == sum(sources.values())
        assert lead == min(sources)
    assert (card == 2) == (sum(sources.values()) == 1)
    return card


def ceil_div(a, b):
    return -(-a // b)


def log_near_one(num, den):
    """Enclose log(num/den) by 2*atanh(z), with 0 <= z <= 1/3."""
    a, b = num - den, num + den
    assert 0 <= 3 * a <= b
    l, h = SCALE * a // b, ceil_div(SCALE * a, b)
    lo = hi = 0
    for i in range(18):
        t = 2 * i + 1
        lo += l // t
        hi += ceil_div(h, t)
        l = l * a * a // (b * b)
        h = ceil_div(h * a * a, b * b)
    # The rest after term 35 is at most 2*z^37/(37*(1-z^2)).
    return 2 * lo, 2 * hi + ceil_div(18 * h, 8 * 37)


LOG_TWO = log_near_one(2, 1)


def log_bounds(x):
    e = x.bit_length() - 1
    a, b = log_near_one(x, 1 << e)
    return e * LOG_TWO[0] + a, e * LOG_TWO[1] + b


def crest(t):
    return sum(sign * (t // d) for d, sign in WEIGHTS)


def run_check(t):
    low = sum(int(t >= x) for x in (1, 11, 17, 23)) - sum(int(t >= x) for x in (10, 15, 21, 28))
    high = sum(int(t >= x) for x in (1, 13, 17, 19, 73)) - sum(int(t >= x) for x in (14, 15, 20))
    c = crest(t)
    assert 0 <= c <= 2 and low <= c <= high and c == crest(t + W)
    if 20 <= t <= 72:
        assert c <= 1
    return c


def wheel_step(x, rows):
    """Compare both sides of the factorial identity in exact prime exponents."""
    f = rows[x]
    left, right = Counter(), Counter()
    for d, sign in WEIGHTS:
        if pulse(d, x):
            for p, e in rows[x // d].items():
                left[p] += sign * e
    for p, e in f.items():
        u = x
        for _ in range(e):
            u //= p
            right[p] += crest(u) - crest(u - 1)
    assert left == right
    return sum(abs(v) for v in left.values())


def barriers(depth):
    high, last = 0, 0
    for x in range(1, TOP):
        high = max(high, x - 1 + depth[x - 1])
        if high <= x:
            last = x
    return last


def certificate(depth):
    """Farthest-reach intervals and a dual lower bound on their number."""
    start = 99840
    assert barriers(depth) == start
    endpoint = [i + v - 1 for i, v in enumerate(depth)]
    critical, rows = [], []
    t = start + 1
    while t < TOP:
        critical.append(t)
        m = max(range(start, t), key=endpoint.__getitem__)
        assert m < t <= endpoint[m]
        rows.append([m, depth[m], t, endpoint[m]])
        t = endpoint[m] + 1
    # No witness covers two critical points. Those before start cover none.
    assert max(endpoint[:start]) < critical[0]
    for m in range(start, TOP):
        assert sum(m < x <= endpoint[m] for x in critical) <= 1
    proof = (Path(__file__).parent / "Erdos413BigOmegaBarrier100k.lean").read_text()
    used = [(int(m), int(k)) for m, k in re.findall(r"have e\d+ : bigOmega (\d+) = (\d+)", proof)]
    assert len(used) == len(critical)
    assert all(depth[m] == k for m, k in used)
    assert all(any(m < x < m + k for m, k in used) for x in range(start + 1, TOP))
    return {"minimum": len(critical), "independent_points": critical,
            "optimal_cover_m_depth_first_last": rows, "lean_m_depth": used,
            "largest_below_bound": start}


def bands(rows, primes, cards, ref):
    first, third = {}, {}
    core = [d for d in range(2, 37) if pulse(2 * cards[d], d)]
    assert 4 * cards[36] == 36
    for d in core:
        for p in primes:
            if d * p > TOP:
                break
            if p > max(rows[d]):
                x = d * p
                assert x in ref and x not in first and max(rows[x]) == p
                first[x] = [d, p]
    expected = 0
    for p in primes:
        if p <= 3:
            continue
        if 36 * p * p >= TOP:
            break
        expected += bisect_right(primes, TOP // (36 * p)) - bisect_right(primes, p)
        for q in primes:
            x = 36 * p * q
            if x > TOP:
                break
            if q > p:
                assert x in ref and x not in first and x not in third
                assert max(rows[x]) == q and max(rows[x // q]) == p
                third[x] = [36, p, q]
    projected = {x for x in ref if x > 1 and x // max(rows[x]) in core
                 and rows[x][max(rows[x])] == 1}
    assert projected == first.keys()
    assert len(third) == expected
    ft = {x for x in ref if pulse(36,x) and len(rows[x // 36]) == 2 and
          min(rows[x // 36]) > 3 and sum(rows[x // 36].values()) == 2}
    assert ft == third.keys()
    return {"core_limit": 36, "cores": core, "one_extension": len(first),
            "base36_two_extensions": expected, "combined": len(first) + len(third),
            "base36_only_one_extension": sum(v[0] == 36 for v in first.values()),
            "first_base36": min(third), "owners": third[min(third)]}


def main():
    assert __debug__
    bank = square_bank(isqrt(TOP))
    rows, total, distinct, cards = [{}], [0], [0], [0]
    primes, ref, anchors = [], set(), {}
    slope_misses = wheel_changes = 0
    best, runner, best_upper = SCALE * 10, SCALE * 10, SCALE * 10
    prod_lo = prod_hi = SCALE
    worst = 0
    psi_lo = psi_hi = 0
    levels = Counter()
    for n in range(1, TOP + 1):
        t, r = divmod(n,W)
        f = flicker(t, r, bank)
        a, b, reg = clock(f)
        tau = independent_check(n, f, total)
        cards.append(tau)
        rows.append(f)
        total.append(b)
        distinct.append(a)
        levels[tuple(reg)] += 1
        if pulse(tau, n):
            ref.add(n)
        if b == 1:
            primes.append(n)
            prod_lo = prod_lo * (n - 1) // n
            prod_hi = ceil_div(prod_hi * (n - 1), n)
        assert len(primes) <= 2 * len(ref)
        if a == 1:
            dl, dh = log_bounds(next(iter(f)))
            psi_lo += dl
            psi_hi += dh
        run_check(n)
        wheel_changes += wheel_step(n, rows)
        lo, hi = log_bounds(n)
        err = 1_000_000_000_000_000_000_000_000 * (lo + SCALE)
        assert 94107 * n * SCALE <= 100000 * (psi_lo + err)
        assert 100000 * (psi_hi - err) <= 106263 * n * SCALE
        if psi_lo * 100000 < 94107 * n * SCALE or psi_hi * 100000 > 106263 * n * SCALE:
            assert psi_hi * 100000 < 94107 * n * SCALE or psi_lo * 100000 > 106263 * n * SCALE
            slope_misses = n
        if n >= 3:
            low = (3 * lo * prod_lo) // SCALE - SCALE
            high = ceil_div(3 * hi * prod_hi, SCALE) - SCALE
            assert 0 < low <= high
            if low < best:
                runner, best, worst, best_upper = best, low, n, high
            else:
                runner = min(runner, low)
        if n in (1,10,100,1000,10000,TOP):
            anchors[str(n)] = {"refactorable": len(ref), "primes": len(primes),
               "psi_interval": [psi_lo, psi_hi], "colton_slack": 2 * len(ref) - len(primes)}
    assert bank == [p for p in primes if p <= isqrt(TOP)] and best_upper < runner
    assert sum(levels.values()) == TOP
    assert [v["refactorable"] for v in anchors.values()][:5] == [1,4,16,92,665]
    result = bands(rows, primes, cards, ref)
    x = 99840
    t, r = divmod(x, W)
    a, b, reg = clock(rows[x])
    sharp = certificate(total)
    no_repeats = barriers(distinct)
    assert a == 4 and b == 12
    assert no_repeats != sharp["largest_below_bound"]
    return {
        "mission": "P6-PEGBOARD-V341-COLTON-MERTENS-BARRIER",
        "all_checks_ok": True, "range_inclusive": [1,TOP], "scale": SCALE,
        "native_operator_receipts": {"extendBankLead": len(bank), "clock_indexed": sum(levels.values()),
            "two_band_lower": result["combined"], "wheel210_identity": len(rows)-1},
        "operator_details": {
            "extendBankLead": {"prime_bank_size": len(bank), "complete_through": isqrt(TOP),
                               "next_square_exclusive": (isqrt(TOP)+1)*(isqrt(TOP)+1)},
            "clock_indexed": {"example": x, "anchor": W, "wave": t, "slot": r,
                "strikes_p_depth_cofactor": [[p,e,x//p] for p,e in rows[x].items()],
                "tau": cards[x], "support_total": [a,b], "k_j_ell_s_B": reg, "profiles": len(levels)},
            "two_band_lower": result,
            "wheel210_identity": {"crest_period": [run_check(t) for t in range(W)],
                "exponent_steps_checked": TOP, "total_absolute_step": wheel_changes,
                "last_unpadded_slope_miss_through_limit": slope_misses},
        },
        "paired": {"EFT-ON": {"full_depth_last_barrier": sharp["largest_below_bound"],
            "both_core_bands": result["combined"]},
            "EFT-OFF": {"distinct_only_last_barrier": no_repeats, "first_band": result["one_extension"]},
            "independent_divisor_pair_checks": TOP, "depth_mismatches": 0},
        "erdos_1141_mertens_third": {"inputs": TOP-2, "minimum_at": worst,
            "min_3logn_product_minus_one_scaled": [best, best_upper],
            "other_points_lower_bound_scaled": runner},
        "refactorable_and_psi": anchors, "colton_finite_domain": [1,TOP],
        "erdos_413": sharp
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
