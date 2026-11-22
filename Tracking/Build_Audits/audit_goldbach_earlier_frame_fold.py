"""Check the earlier-frame fold, its square-root boundary and primorial-stride packing."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from math import isqrt
from pathlib import Path

from audit_goldbach_witness_return import Arithmetic, save


REVERSE_BYTE = bytes(int(f"{i:08b}"[::-1], 2) for i in range(256))
STRIDES = ((2, 1), (2, 8), (6, 2), (30, 3), (210, 1), (420, 1), (420, 4))


def fold(bits, top):
    """Reflect finite addresses p to top-p, discarding addresses above top."""
    size = (top+8)//8
    clipped = bits & ((1 << (top+1))-1)
    rev = clipped.to_bytes(size, "little").translate(REVERSE_BYTE)
    return int.from_bytes(rev, "big") >> (8*size-1-top)


def addresses(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length()-1
        bits ^= bit


def proper_owner(n):
    if n < 2:
        return 0
    for q in range(2, isqrt(n)+1):
        if n % q == 0:
            return q
    return n


def prime_mask(limit):
    flags = bytearray([1])*(limit+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return sum(1 << n for n, flag in enumerate(flags) if flag)


def small_replay(limit):
    primes = prime_mask(limit)
    checked = sum(1 << n for n in range(2, limit+1) if proper_owner(n) == n)
    assert checked == primes
    reversed_primes = fold(primes, limit)

    @cache
    def old(f):
        return primes & (reversed_primes >> (limit-f))

    @cache
    def with_predecessor(shifts):
        covered = 0
        for d in shifts:
            covered |= primes << d
        return primes & covered

    modes = [(str(s), k, tuple(s*j for j in range(1, k+1)),
              tuple(s*j for j in range(1, k+1))) for s, k in STRIDES]
    modes.append(("asymmetric", 0, (2, 30), (6, 12)))
    rows = defaultdict(Counter)
    packing = Counter()
    for e in range(4, limit+1, 2):
        physical = (1 << (e+1))-1
        target = old(e)
        for label, k, left, right in modes:
            old_left = old_right = moved = explicit = 0
            for i in left:
                if i <= e:
                    panel = old(e-i)
                    old_left |= panel
                    moved |= panel << i
                    for j in right:
                        if i+j <= e:
                            explicit |= (panel << i) & old(e-j)
            for j in right:
                if j <= e:
                    old_right |= old(e-j)
            replay = old_right & fold(old_left, e)
            assert replay == explicit == (moved & old_right)
            left_mask = with_predecessor(left)
            right_mask = with_predecessor(right)
            assert replay == (left_mask & fold(right_mask, e))
            left_edge = (primes & physical) & ~left_mask
            right_edge = (primes & physical) & ~right_mask
            paid_left = left_edge & (reversed_primes >> (limit-e))
            paid_right = right_edge & (reversed_primes >> (limit-e))
            assert target == (replay | paid_left | fold(paid_right, e))
            count = rows[(label, k, e % 12)]
            count["targets"] += 1
            count["targets_reached"] += bool(replay)
            count["full_donors"] += target.bit_count()
            count["reconstructed_donors"] += replay.bit_count()
            if not replay:
                count["last_empty_fold"] = e
            if k:
                stride = int(label)
                marked = 0
                for j in range(k+1):
                    shifted_edge = left_edge << (stride*j)
                    assert not marked & shifted_edge
                    marked |= shifted_edge
                assert left_edge.bit_count()*(k+1) <= e+stride*k
                packing["boundary_checks"] += 1

        if e % 12 == 0:
            for stride in (2, 6, 30, 210, 420):
                count = target.bit_count()
                if count <= stride:
                    continue
                k = e//(count-stride)+1
                assert e+stride*k < count*(k+1)
                for j in range(1, k+1):
                    d = stride*j
                    overlap = target & (target >> d)
                    if overlap:
                        x = next(addresses(overlap))
                        assert proper_owner(x+d) == x+d
                        assert proper_owner(e-x) == e-x and x+d+(e-x) == e+d
                        assert proper_owner(x) == x and proper_owner(e-x-d) == e-x-d
                        assert x+(e-x-d) == e-d
                        packing["symmetric_steps"] += 1
                        break
                else:
                    raise AssertionError((e, stride, k))
    summary = [dict(stride=s, max_steps=k, rail=rail,
                    last_empty_fold=c.get("last_empty_fold", 0), **{a: v for a, v in c.items()
                                                                    if a != "last_empty_fold"})
               for (s, k, rail), c in rows.items()]
    return summary, packing


def prefix_fixtures():
    targets = (3_933_720, *range(223_092_870, 223_092_882, 2))
    tile = 2_310
    ar = Arithmetic(max(targets), tile)
    low_primes = [p for p in ar.primes if p <= tile]
    results = []
    for e in targets:
        expected = {p for p in low_primes if ar.prime(e-p)}
        for k in (1, 4):
            shifts = tuple(420*j for j in range(1, k+1))
            bank = set()
            for d in shifts:
                f = e-d
                for p in low_primes:
                    if ar.prime(f-p):
                        bank.update((p, f-p))
            found = {p for p in bank if p <= tile and e-p in bank}
            assert found == {p for p in expected if any(ar.prime(p-d) for d in shifts)
                            and any(ar.prime(e-p-d) for d in shifts)}
            assert found
            p = min(found)
            q = e-p
            i = next(d for d in shifts if ar.prime(p-d))
            j = next(d for d in shifts if ar.prime(q-d))
            assert p-i+q == e-i and p+q-j == e-j and p+q == e
            assert all(proper_owner(v) == v for v in (p-i, q-j, p, q))
            results.append(dict(target=e, rail=e % 12, tile_hi=tile, stride=420, max_steps=k,
                                true_lower=len(expected), folded_lower=len(found), lower=p, upper=q,
                                left_shift=i, right_shift=j, old_frame_left=e-i,
                                old_frame_right=e-j, base=e-i-j))
    return results


def square_tail_replay():
    ar = Arithmetic(20000, 20000)
    counts = Counter()
    example = None
    for stride, z in ((6, 5), (30, 7), (210, 11), (2310, 13)):
        for f in range(20, 2001, 2):
            donors = [p for p in ar.primes if z <= p <= min(f, z**3-1) and ar.prime(f-p)]
            for k in (1, 2, 3):
                selected = [x for x in donors if x+stride*k < z**3]
                if not selected:
                    continue
                lo, hi = min(selected)+stride, max(selected)+stride*k
                products = ar.catalog(z, lo, hi)
                for x in selected:
                    for j in range(1, k+1):
                        n = x+stride*j
                        assert ar.head_clear(n, z) and ((n in products) == (not ar.prime(n)))
                counts["eligible"] += 1
                if len(products) < len(selected)*k:
                    steps = {j for j in range(1, k+1)
                             if any(ar.prime(x+stride*j) for x in selected)}
                    assert steps
                    counts["certificates"] += 1
                    if k > 1 and 1 not in steps and example is None:
                        example = (f, stride, z, k, selected, sorted(products), sorted(steps))
    return counts, example


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--limit", type=int, default=6000)
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    summary, packing = small_replay(args.limit)
    fixtures = prefix_fixtures()
    counts, example = square_tail_replay()
    save(args.out/"Goldbach_Earlier_Frame_Fold_Rails_2026-11-21.csv", summary)
    save(args.out/"Goldbach_Earlier_Frame_Fold_Examples_2026-11-21.csv", fixtures)
    for mode in (*STRIDES, ("asymmetric", 0)):
        subset = [r for r in summary if r["stride"] == str(mode[0]) and r["max_steps"] == mode[1]]
        print(mode, *(sum(r[k] for r in subset) for k in
              ("targets", "targets_reached", "full_donors", "reconstructed_donors")),
              max(r["last_empty_fold"] for r in subset))
    print("Packing", dict(packing), "square tail", dict(counts), "later step", example)
    print("Boundary fixtures", fixtures[:3])


if __name__ == "__main__":
    main()
