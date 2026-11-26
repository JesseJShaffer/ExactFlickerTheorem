"""Replay the archived Peano turnover and the prescribed-target square-root test."""

import csv
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import reduce
from math import gcd, isqrt, prod
from operator import and_
from pathlib import Path


START, STOP = 27 * 510510, 28 * 510510
CAP, FIRST = 7401, 3701
ARCHIVE = Path(__file__).resolve().parents[3] / "ES_Zeros" / "Python" / "research_caterpillar_chain"


def prime_table(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p :: p] = bytes(len(range(p * p, limit + 1, p)))
    return flags


def archive_replay(prime):
    wheel = prod(p for p in range(2, 20) if prime[p])
    with (ARCHIVE / "caterpillar_peano_turnover_summary.csv").open() as source:
        records = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(source)]
    for row in records:
        m, dest = row["m_pred"], row["N_dest"]
        assert dest == m + 1
        def lower_primes(mid):
            return {p for p in range(mid - (mid - 1) // 3, mid) if p % 2 and prime[p]}
        old, new = lower_primes(m), lower_primes(dest)
        win = {p for p in old if prime[2*m-p]}
        next_win = {p for p in new if prime[2*dest-p]}
        shared = old & new
        released, blocked = (next_win - win) & shared, (win - next_win) & shared
        old_blocked = shared - win
        assert all(gcd(2*m-p, 2*dest-p) == 1 for p in old_blocked)
        rough = sum(gcd(2*m-p, wheel) == 1 for p in released)
        rough_loss = sum(gcd(2*dest-p, wheel) == 1 for p in blocked)
        measured = dict(Phys_Supply_m=len(old), Phys_Supply_N=len(new), Win_m=len(win),
                        Win_N=len(next_win), Twin_Retained=len(win & next_win),
                        Rel_Total=len(released), Blk_Total=len(blocked), Rel_FromRough=rough,
                        Blk_ByRough=rough_loss, Rough_Net_Delta=rough-rough_loss,
                        OwnerEscape_Verified=len(old_blocked), Entrant_Win=len(next_win-old),
                        Exit_Win=len(win-new))
        assert all(row[k] == v for k, v in measured.items()), (m, measured, row)
    print(f"Archive: {len(records)} K2 transitions, {len(measured)} fields each,"
          f" rough deltas {[r['Rough_Net_Delta'] for r in records]}")


def small_square_stops(prime):
    cases = restored = 0
    for E in range(4, 1002, 2):
        q = max([2] + [p for p in range(2, isqrt(E-2)+1) if prime[p]])
        head = [p for p in range(2, q) if prime[p]]
        for a in range(2, E//2+1):
            b, M, r = E-a, E//2, E//2-a
            raw = a % q != 0 and b % q != 0
            assert raw == (a % q not in (0, E % q)) == ((M*M+(q-1)*r*r) % q != 0)
            earlier = all((n == p or n % p) for p in head for n in (a, b))
            proper = (a == q or a % q) and (b == q or b % q)
            assert bool(earlier and proper) == bool(prime[a] and prime[b])
            restored += bool(earlier and proper and not raw)
            cases += 1
    print(f"Raw and proper Cayley masks: {cases} physical rows, {restored} winning seed restorations")


def packed(flags):
    bits = bytearray((len(flags) + 7) // 8)
    for i, flag in enumerate(flags):
        if flag:
            bits[i // 8] |= 1 << (i % 8)
    return int.from_bytes(bits, "little")


def extreme_count(rays, targets, maximum=False):
    """Bit-sliced integer addition followed by a minimum/maximum over target positions."""
    planes = []
    for ray in rays:
        carry = ray & targets
        for k in range(len(planes)):
            planes[k], carry = planes[k] ^ carry, planes[k] & carry
        if carry:
            planes.append(carry)
    indices, value = targets, 0
    for bit in reversed(planes):
        ones, zeros = indices & bit, indices & ~bit
        take_ones = bool(ones) if maximum else not zeros
        value = 2 * value + take_ones
        indices = ones if take_ones else zeros
    return value, START + (indices & -indices).bit_length() - 1


def bisection_replay(products):
    leaves, splits = [], Counter()

    def visit(lo, hi, depth):
        count = bisect_right(products, hi-4) - bisect_left(products, lo-CAP)
        if count <= 5:
            leaves.append((lo, hi, depth, count))
            return
        for grid in (510510, 30030, 2310, 210, 30, 6, 2):
            middle = (lo+hi) // (2*grid) * grid
            if lo < middle < hi:
                splits[grid] += 1
                break
        else:
            middle = (lo+hi) // 2
        assert lo < middle < hi
        visit(lo, middle, depth+1)
        visit(middle, hi, depth+1)

    visit(START, STOP, 0)
    assert leaves[0][0] == START and leaves[-1][1] == STOP
    assert all(left[1] == right[0] for left, right in zip(leaves, leaves[1:]))
    assert len(leaves) == 42 and max(x[2] for x in leaves) == 12
    print(f"Bisection: {len(leaves)} leaves, depth {max(x[2] for x in leaves)},"
          f" widths {min(h-l for l,h,_,_ in leaves)} to {max(h-l for l,h,_,_ in leaves)},"
          f" splits {dict(sorted(splits.items(), reverse=True))}")


def band_replay(prime):
    begin, width = START-CAP, STOP-START
    parent = bytearray([1]) * (STOP-begin)
    for p in range(2, FIRST):
        if prime[p]:
            start = max(p*p, begin)
            offset = start + (-start) % p - begin
            parent[offset::p] = bytes(len(range(offset, len(parent), p)))
    sources = [q for q in range(FIRST, isqrt(STOP-1)+1) if prime[q]]
    products = sorted((q*r, q, r) for q in sources
                      for r in range(max(q, (begin+q-1)//q), (STOP-1)//q+1) if prime[r])
    values = [n for n, _, _ in products]
    assert values == [n for n in range(begin, STOP) if parent[n-begin] and not prime[n]]
    bisection_replay(values)
    addresses = [a for a in range(3, CAP+1, 2) if prime[a]]
    earlier, actual = packed(parent), packed(prime[begin:STOP])
    targets = ((1 << width) - 1) // 3
    remaining = targets
    for block in (673, 313, 149):
        groups = [0] * 11
        for a in addresses:
            groups[(a // block) % 11] |= earlier >> (CAP-a)
        miss = targets & ~reduce(and_, groups)
        remaining &= miss
        print(f"Group width {block}: {miss.bit_count()} misses alone, {remaining.bit_count()} cumulative")
    assert not remaining
    loads = Counter(bisect_right(values, E-3) - bisect_left(values, E-CAP)
                    for E in range(START, STOP, 2))
    assert max(loads) == 5 and sum(loads.values()) == width//2
    for name, bits, maximum in (("parents", earlier, False), ("prime pairs", actual, False),
                                ("proper losses", earlier ^ actual, True)):
        count, E = extreme_count((bits >> (CAP-a) for a in addresses), targets, maximum)
        direct = sum(bool((bits >> (E-a-begin)) & 1) for a in addresses)
        assert count == direct
        print(f"{name} {'maximum' if maximum else 'minimum'} {count} at E={E}")
    print(f"Upper sources {sources}")
    print(f"{len(values)} prime products including {sum(q == r for _, q, r in products)} squares,"
          f" local histogram {dict(sorted(loads.items()))}")


if __name__ == "__main__":
    prime = prime_table(STOP)
    archive_replay(prime)
    small_square_stops(prime)
    band_replay(prime)
