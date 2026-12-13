#!/usr/bin/env python3
"""First marked obstructions and an indexed F47 replay. Run with python3 -B.

The evaluator uses guarded prime-power clocks and the square-cutoff quotient.
Direct divisor enumeration is an independent check only. No archive imports.
"""
from collections import Counter, defaultdict
from functools import lru_cache
import json
from math import factorial, isqrt, prod
from pathlib import Path
import sys


def pulse(d, x):
    return x // d - (x - 1) // d


def generated_primes(limit):
    """#171 ordered first-incidence bank, including prime-self protection."""
    bank = []
    for x in range(2, limit + 1):
        if not any(pulse(p, x) for p in bank if p * p <= x):
            bank.append(x)
    return bank


def prefix(W, bank):
    head = []
    z = 1
    for p in bank:
        if z == W:
            return tuple(head), p
        z *= p
        head.append(p)
    raise ValueError("Missing primorial or next prime")


def unit_slots(A, head):
    return tuple(r for r in range(1, A) if all(not pulse(p, r) for p in head))


@lru_cache(None)
def inverse_step(A, p, pe):
    """The conditioned carrier has no p dividing A. Lift the inverse one tier at a time."""
    assert not pulse(p, A)
    if pe == p:
        u = next(j for j in range(1, p) if (A * j) % p == 1)
    else:
        u = inverse_step(A, p, pe // p)
        u = (u * (2 - A * u)) % pe
    assert (A * u) % pe == 1
    return u


def depth_bit(A, t, r, p, pe):
    # F1/F3, reduced clock period pe on these lanes.
    beta = (-r * inverse_step(A, p, pe)) % pe
    value = int(t % pe == beta)
    assert value == pulse(pe, A * t + r)
    return value


def full_profile(A, t, r, q, bank, counts):
    x = A * t + r
    sources = []
    peeled = 1
    assert bank[-1] >= isqrt(x)
    for p in bank:
        if p * p > x:
            break
        if p < q:
            continue
        bit = depth_bit(A, t, r, p, p)
        e, pe = 1, p
        while bit:
            nxt = depth_bit(A, t, r, p, pe * p)
            if bit - nxt == 1:
                sources.append((p, e))
                peeled *= pe
                counts["wavesetExactSelector"] += 1
            bit, pe, e = nxt, pe * p, e + 1
    # F22 and #088. Only one quotient can remain above the square horizon.
    u = x // peeled
    assert peeled * u == x
    if u > 1:
        assert u * u > x
        sources.append((u, 1))
    counts["sqrtQuotientShear"] += 1
    return tuple(sources)


def exact_species(hits):
    """#026 indexedRSC5Of. The primary key is injective on the indexed record."""
    k = j = ell = s = B = 0
    R = S = C = 1
    for p, e in hits:
        cb = min(e % 2, e // 2)
        lin = e % 2 - cb
        sq = e // 2 - cb
        k += lin
        j += int(sq > 0)
        ell += cb
        s += int(sq > 0) * cb
        B += sq
        if lin:
            R *= p
        if cb:
            C *= p
        for _ in range(sq):
            S *= p
        assert lin + 2 * sq + 3 * cb == e
    assert k + j + ell - s == len(hits)
    assert k + 2 * B + 3 * ell == sum(e for _, e in hits)
    key = f"P-{k}" if not j and not ell else f"P-{k}/SQ-{j}/C-{ell}/shared-{s}/B-{B}"
    return key, dict(k=k, j=j, j0=j-s, ell=ell, c0=ell-s, s=s, B=B), (R, S, C)


def independent_factors(x):
    """Reference only. No shared bank, phase, factor ordering, or primality table."""
    result = []
    v = x
    for d in range(2, isqrt(x) + 1):
        e = 0
        while v % d == 0:
            v //= d
            e += 1
        if e:
            result.append((d, e))
    if v > 1:
        result.append((v, 1))
    return tuple(result)


def read(A, W, t, r, q, bank, counts):
    x = A * t + r
    hits = full_profile(A, t, r, q, bank, counts)
    key, indexed, (R, S, C) = exact_species(hits)
    assert hits == independent_factors(x)
    assert R * S * S * C * C * C == (R*C) * (S*C) * (S*C) == x
    assert (key == "P-1") == (hits == ((x, 1),))
    tail = bank[bank.index(q):]
    assert len(hits) <= len(tail) and prod(tail[:len(hits)]) <= x
    counts["korialPrimeProdNat"] += 1
    counts["indexedRSC5Of"] += 1
    return dict(x=x, A=A, W=W, t_wave=t, r_slot=r, primorial_grid=divmod(x, W),
                sources=hits, species=key, indexed=indexed, RSC=(R, S, C),
                little_omega=len(hits), big_omega=sum(e for _, e in hits))


def clock_value(W, p, x, bank):
    head, _ = prefix(W, bank)
    periodic = pulse(p, x) * int(all(not pulse(a, x) for a in head))
    return periodic, int(p*p <= x) * periodic


def proper_row(row, U, bank, counts):
    x, W = row["x"], row["W"]
    t, r = row["primorial_grid"]
    proper = [p for p, _ in row["sources"] if p*p <= x]
    chosen = []
    for p in proper:
        u, rem = divmod(x, p)
        assert rem == 0 and p <= u
        assert x % (p * W) == r + W * (t % p)
        assert x % (p * p) == p * (u % p)
        assert (x + 1) // (p + 1) < u
        counts["owner_grid_shear"] += 1
        before = x - p * W
        # #166 tests birth and post-birth on a stride, without presuming LPF persistence.
        if before >= 0:
            periodic, old = clock_value(W, p, before, bank)
            periodic_new, new = clock_value(W, p, x, bank)
            assert periodic_new == periodic == 1
            assert new - old == periodic * int(before < p*p <= x)
            counts["newtons_shadow_clock_stride_cancel"] += 1
        bound = min(p - 1, isqrt(U // p))
        if not any(pulse(a, u) for a in bank if a <= bound):
            chosen.append(p)
        counts["cofactor_square_horizon_first_owner_iff"] += 1
    assert chosen == proper[:1]
    row.update(proper=proper, excess=len(proper)-len(chosen),
               inverse_shadow=int(not proper), owner=chosen[0] if chosen else None)
    assert bool(row["inverse_shadow"]) == (row["species"] == "P-1")
    if not chosen:
        return
    p = chosen[0]
    u, rem = divmod(x, p)
    b = row["sources"][-1][0]
    assert (p // W) * (p // W) * W <= t
    assert p == row["sources"][0][0] and x == (x // b) * b
    counts["composite_in_wave_m_lpf_source_wave_bound"] += 1
    row.update(u_cof=u, rem=rem, gpf=b, gpf_cofactor=x // b,
               lifted_remainder=x % (p*W), diagonal_quotient=(x+1)//(p+1))
    if p < u:
        # #086 uses both Unit and Squares processions with the strict-order guard.
        detected = [a for a in range(2, isqrt(x)+1) if pulse(a, x)]
        pinc = min(detected) == max(detected) == p
        assert pinc == (row["species"] == "P-2" or u == p*p)
        row.update(pincer=pinc, cube_exception=(u == p*p))
        counts["screened_pincer"] += 1


def ledger(rows, W, q, h, base, bank, counts):
    """One physical set, three disjoint partitions. All copies share the same clocks."""
    U = (base + h) * W - 1
    cols = defaultdict(list)
    left, right, cof = Counter(), Counter(), Counter()
    sources = Counter()
    shadow = set()
    for row in rows:
        assert base * W <= row["x"] <= U
        proper_row(row, U, bank, counts)
        cols[row["r_slot"]].append(row)
        sources.update(row["proper"])
        if row["owner"] is not None:
            left[row["owner"]] += 1
            right[row["gpf"]] += 1
            cof[row["gpf_cofactor"]] += 1
            shadow.add(row["x"])
    assert len(shadow) == sum(left.values()) == sum(right.values()) == sum(cof.values())
    counts["three_owner_ledgers"] += 1
    credit = sum(row["excess"] for row in rows)
    primes = [row["x"] for row in rows if row["species"] == "P-1"]
    assert len(primes) + len(shadow) == len(rows)
    assert len(rows) + credit == len(primes) + sum(sources.values())
    if h <= q:
        assert all(c <= len(cols) for c in sources.values())
        for col in cols.values():
            contributors = [p for row in col for p, _ in row["sources"]]
            size = len(contributors)
            assert size == len(set(contributors))
            offset = bank.index(q)
            assert offset + size <= len(bank)
            assert prod(bank[offset:offset+size]) <= prod(contributors) <= prod(row["x"] for row in col)
            counts["column_korial_birth"] += 1
    return dict(start=base, height=h, span=[base*W, U+1], slots=len(rows), primes=primes,
                first_owners=dict(left), greatest_owners=dict(right), quotient_fibers=dict(cof),
                later_proper_sources=credit, raw_proper_hits=sum(sources.values()))


def collapse(key):
    return "P_B" if "/" not in key and key != "P-1" else key


def turnover(previous, current, counts):
    assert previous.keys() == current.keys()
    flow, coarse = Counter(), Counter()
    lost = []
    for r, prior in previous.items():
        nxt = current[r]
        assert prior["x"] + prior["A"] == nxt["x"] and prior["r_slot"] == nxt["r_slot"] == r
        a, b = prior["species"], nxt["species"]
        flow[a, b] += 1
        coarse[collapse(a), collapse(b)] += 1
        if a != b and collapse(a) == collapse(b):
            lost.append([r, a, b])
    for k in {v["species"] for v in (*previous.values(), *current.values())}:
        assert sum(n for (a, _), n in flow.items() if a == k) == sum(v["species"] == k for v in previous.values())
        assert sum(n for (_, b), n in flow.items() if b == k) == sum(v["species"] == k for v in current.values())
    counts["indexed_F47_marginals"] += len(previous)
    return {"EFT_ON": {a + " -> " + b: v for (a, b), v in flow.items()},
            "EFT_OFF_P_B": {a + " -> " + b: v for (a, b), v in coarse.items()},
            "lost_transitions": lost}


def waves(W, A, times, bank, counts):
    head, q = prefix(W, bank)
    assert A % W == 0 and all(p in head for p, _ in independent_factors(A))
    slots = unit_slots(A, head)
    assert len(slots) == A // W * prod(p-1 for p in head)
    return {t: {r: read(A, W, t, r, q, bank, counts) for r in slots} for t in times}


def small_ruler(bank, counts):
    data = waves(6, 6, range(1, 21), bank, counts)
    first = {}
    pairs = {}
    for h in range(1, 6):
        for t in range(1, 22-h):
            rows = [row for i in range(h) for row in data[t+i].values()]
            result = ledger(rows, 6, 5, h, t, bank, counts)
            ref = [x for x in range(t*6, (t+h)*6) if independent_factors(x) == ((x, 1),)]
            assert result["primes"] == ref
            if h in (1, 2) and not ref and h not in first:
                first[h] = t
                pairs[h] = dict(ledger=result, rows=rows,
                                arrivals=turnover(data[t-1], data[t], counts))
            if h == 2 and t < 19:
                group = [t*6+r for r in (1, 5, 7)]
                cover = {p: [x for x in group if pulse(p, x)] for p in (5, 7)}
                assert all(len(vals) <= 1 for vals in cover.values())
                assert any(x in ref for x in group)
                counts["six_cross_boundary_deficit"] += 1
    assert first == {1: 15, 2: 19}
    assert data[4][5]["x"] == 29 and data[4][5]["species"] == "P-1"
    return {"first": first, "witnesses": pairs, "full_wave_indices": [1, 20],
            "live_24_to_30": data[4][5], "expiry_turnover_19_to_20": turnover(data[19], data[20], counts)}


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    bank = generated_primes(257)
    counts = Counter()
    small = small_ruler(bank, counts)
    controls = []
    for W in (30, 210):
        head, q = prefix(W, bank)
        data = waves(W, W, range(1, q+1), bank, counts)
        for t in range(1, q):
            turnover(data[t], data[t+1], counts)
        rows = [row for wave in data.values() for row in wave.values()]
        block = ledger(rows, W, q, q, 1, bank, counts)
        controls.append({k: block[k] for k in ("height", "span", "slots", "later_proper_sources",
                                                "raw_proper_hits")} | dict(W=W, prime_count=len(block["primes"])))
        # q-copy prefix conservation, independent of subsequent survival.
        old = unit_slots(W, head)
        new = unit_slots(q*W, head + (q,))
        assert len(new) == (q-1)*len(old)
        assert all(sum(pulse(q, i*W+r) for i in range(q)) == 1 for r in old)
        counts["struck_copy"] += len(old)
    A = factorial(5)
    tiles = waves(30, A, (7, 8, 9, 10, 36, 141), bank, counts)
    flow = {t: turnover(tiles[t], tiles[t+1], counts) for t in (7, 8, 9)}
    assert [41, "P-3", "P-2"] in flow[8]["lost_transitions"]
    assert tiles[141][97]["species"] == "P-4"
    assert tiles[36][41]["indexed"]["j"] == 1
    factorial_view = dict(anchor=A, W=30, slot_41=[tiles[t][41] for t in (7, 8, 9, 10, 36)],
                          first_P4=tiles[141][97], F47=flow,
                          histograms={t: dict(Counter(row["species"] for row in wave.values()))
                                      for t, wave in tiles.items()})
    # Isolated depth controls exercise both shared S,C and the independent SQ register.
    depth_rows = [read(6, 6, x//6, x%6, 5, bank, counts) for x in (625, 3125, 15625)]
    assert [row["indexed"]["s"] for row in depth_rows] == [0, 1, 0]
    assert [row["indexed"]["B"] for row in depth_rows] == [2, 1, 3]
    output = dict(all_checks_ok=True, native_operator_receipts=dict(counts), W6=small,
                  depth_controls=depth_rows,
                  column_checks=controls, factorial_view=factorial_view,
                  scope="Positive marked starts. W=6 covers waves 1..20. The other rulers check identities only.")
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("receipt_native_wave_turnover.json")
    path.write_text(json.dumps(output, sort_keys=True, indent=2) + "\n")
    print(json.dumps({"first": small["first"], "counts": counts}, sort_keys=True))


if __name__ == "__main__":
    main()
