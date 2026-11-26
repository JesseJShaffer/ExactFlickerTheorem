"""Replay fixed semiprime branches through primorial promotions and count reflected GPF owners."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, lcm, prod
from pathlib import Path

import numpy as np

from audit_goldbach_factor_transfers import ceil_root, factorization, native_receipts, write_csv
from audit_goldbach_offset_cofactors import primes_through
from audit_goldbach_primorial_continuation import trial_factors
from audit_goldbach_rail_cells import upper_owners


TEMPLATES = ((0, 5, 7, 817), (2, 7, 19, 1381), (4, 5, 7, 245),
             (6, 5, 7, 1675), (8, 7, 19, 523), (10, 5, 7, 1103))
PROMOTIONS = ((30, 7), (210, 11), (2310, 13))
BLOCKS = ((2*30030, 210), (16*30030, 2310), (16358*2310, 2310))


def promote(rail, q, r, residue, owners):
    a = residue
    while a < 200 or owners[a//2]:
        a += 1716
    base = a+q*r
    assert base % 12 == rail and gcd(a, base) == 1
    assert (base-q) % 11 == (base-r) % 13 == 0
    assert gcd(base-q, base-r) == 1
    shifts = 60*np.arange(7*11*13, dtype=np.int64)
    addresses = (a+shifts, base-q+shifts, base-r+shifts)
    clear = [np.ones(len(shifts), dtype=bool) for _ in addresses]
    local = clear[0].copy()
    rows = []
    clocks = {}
    receipts = []
    head_open = tuple(all(n < p*p or n % p for p in (2, 3, 5)) for n in (a, base-q, base-r))
    promoted = []
    for width, p in ((1, 2), (2, 3), (6, 5), *PROMOTIONS):
        gates = []
        for i, ns in enumerate(addresses):
            quot, slot = np.divmod(ns, width)
            phase = (-slot*pow(width, -1, p)) % p
            signed = np.where(quot % p == phase, p-1, -1)
            assert np.array_equal(signed == p-1, ns % p == 0)
            gate = (ns < p*p) | (signed == -1)
            gates.append(gate)
            clear[i] &= gate
        local &= gates[0] & (gates[1] | gates[2])
        coherent = clear[0] & (clear[1] | clear[2])
        if (width, p) not in PROMOTIONS:
            continue
        promoted.append(p)
        def fixed_count(indices):
            count = len(shifts)
            for source in promoted:
                distinct = len({(a, base-q, base-r)[i] % source for i in indices})
                count = count//source*(source-distinct)
            return count if all(head_open[i] for i in indices) else 0
        assert int(coherent.sum()) == fixed_count((0, 1))+fixed_count((0, 2))-fixed_count((0, 1, 2))
        clocks[width, p, base, a, q, r] = tuple((-n*pow(width, -1, p)) % p for n in (a, base-q, base-r))
        physical = [np.ones(len(shifts), dtype=bool) for _ in addresses]
        for i, ns in enumerate(addresses):
            for small in primes_through(p):
                physical[i] &= (ns < small*small) | (ns % small != 0)
        assert np.array_equal(coherent, physical[0] & (physical[1] | physical[2]))
        assert np.all(~coherent | local)
        rows.append(dict(rail=rail, E=base, a=a, q=q, r=r, width=width, source=p,
                         children=len(shifts), individually_open=int(local.sum()), coherent=int(coherent.sum()),
                         switches=int((local & ~coherent).sum()), original_individually_open=int(local[0]),
                         original_coherent=int(coherent[0])))
        receipts.append((width, base, a, q, r))
    exact = [owners[ns//2] == 0 for ns in addresses]
    full = exact[0] & (exact[1] | exact[2])
    each = np.array([not owners[int(n)//2] and all(
        p*p > base+int(j)-q or p*p > base+int(j)-r
        for p in trial_factors(gcd(base+int(j)-q, base+int(j)-r)))
        for n, j in zip(addresses[0], shifts)])
    assert np.all(~full | coherent) and np.all(~full | each)
    assert each[0] and not full[0]
    rows.append(dict(rail=rail, E=base, a=a, q=q, r=r, width=30030, source="square_root",
                     children=len(shifts), individually_open=int(each.sum()), coherent=int(full.sum()),
                     switches=int((each & ~full).sum()), original_individually_open=int(each[0]),
                     original_coherent=int(full[0])))
    return rows, clocks, receipts


def onset_controls():
    """Run complete two-branch returns at physical prime seeds below the incoming squares."""
    ps = (3, 5, 7, 11)
    shifts = range(0, 2310, 2)
    receipts = []
    for a, q, r in ((3, 5, 7), (5, 3, 7), (7, 3, 5), (11, 3, 5)):
        e = a+q*r
        raw_sets, proper_sets = [], []
        for ds in ((a, e-q), (a, e-r), (a, e-q, e-r)):
            raw = {j for j in shifts if all((j+d) % p for d in ds for p in ps)}
            proper = {j for j in shifts if all(j+d < p*p or (j+d) % p for d in ds for p in ps)}
            restored = {j for j in proper if any(j+d < p*p and (j+d) % p == 0 for d in ds for p in ps)}
            product = 1
            for p in ps:
                product *= p-len({d % p for d in ds})
            assert len(proper) == product+len(restored) and restored == proper-raw
            assert all(any(j+d in ps for d in ds) for j in restored)
            raw_sets.append(raw)
            proper_sets.append(proper)
        assert proper_sets[0] & proper_sets[1] == proper_sets[2]
        raw = raw_sets[0] | raw_sets[1]
        proper = proper_sets[0] | proper_sets[1]
        assert len(raw) > 0 and 0 in proper-raw
        receipts.append((e, len(raw), len(proper)))
    print("Prime-seed returns (E, raw, square-onset)", receipts)


def quadratic_sieve_controls(owners):
    """Check the truncated Selberg square by direct rational expansion on physical progressions."""
    checks = 0
    for e in range(4200, 4212, 2):
        q = next(p for p in (5, 7, 11, 13) if e % p)
        for m in (1, 7, 121):
            source = [p for p in (3, 5, 7, 11, 13) if m % p]
            support = {1: (1, Fraction(1), Fraction(1), 1)}
            for p in source:
                nu = sum((e+m*j)*(e-q*(e+m*j)) % p == 0 for j in range(p))
                assert nu == (1 if p == q or e % p == 0 else 2)
                for d, (mu, g, b, v) in list(support.items()):
                    support[d*p] = (-mu, g*Fraction(nu, p), b*Fraction(nu, p-nu), v*nu)
            ds = [d for d in support if d <= 50]
            G = sum(support[d][2] for d in ds)
            weights = {d: sum(support[t//d][0]*support[t][0]*support[t][2] for t in ds if t % d == 0)
                       / (G*support[d][1]) for d in ds}
            assert weights[1] == 1 and all(abs(v) <= d for d, v in weights.items())
            start = e % m or m
            rs = range(start, (e-1)//q+1, m)
            masks = Counter(prod(p for p in source if r*(e-q*r) % p == 0) for r in rs)
            actual = sum(n*sum(weights[d] for d in ds if mask % d == 0)**2 for mask, n in masks.items())
            main = sum(weights[d]*weights[f]*support[lcm(d, f)][1] for d in ds for f in ds)
            error = sum(abs(weights[d]*weights[f])*support[lcm(d, f)][3] for d in ds for f in ds)
            exact = sum(r > 13 and e-q*r > 13 and r % 2 and not owners[r//2]
                        and not owners[(e-q*r)//2] for r in rs)
            assert main == 1/G and exact <= masks[1] <= actual and abs(actual-len(rs)*main) <= error
            checks += 1
    print(f"{checks} exact rational cofactor-progression sieve controls")


def contiguous_band(owners, primes):
    lo, hi = 420*30030, 26*510510
    es = np.arange(lo, hi, 2)
    pending = es.copy()
    partner = np.zeros((len(es), 2), dtype=np.int32)
    for r in primes[(primes > isqrt(hi)) & (primes <= 5077)]:
        probes = pending[owners[(pending-r)//2] == 0]
        for q in primes[(primes >= 11) & (primes <= 67)]:
            good = owners[(probes-r*q)//2] == 0
            partner[(probes[good]-lo)//2] = (q, r)
            probes = probes[~good]
        pending = pending[partner[(pending-lo)//2, 1] == 0]
        if not len(pending):
            break
    assert not len(pending)
    q, r = partner.T
    a = es-q*r
    assert np.all((a > q*r) & (q < r) & (r*r > es))
    assert not owners[a//2].any() and not owners[(es-r)//2].any()
    records = []
    for rail in range(0, 12, 2):
        slots = np.flatnonzero(es % 12 == rail)
        largest = slots[np.argmax(r[slots])]
        records.append(dict(rail=rail, lo=lo, hi_exclusive=hi, targets=len(slots),
                            largest_first_gpf=int(r[largest]), example_E=int(es[largest]),
                            prime_a=int(a[largest]), lpf_q=int(q[largest]),
                            reflected_prime=int(es[largest]-r[largest])))
    return records


def measure(e, w, window, lo, hi, owners, primes):
    rough = ceil_root(e, 8)
    h = isqrt(e)//2
    max_power = 121
    candidates = primes[primes.searchsorted(lo):primes.searchsorted(hi)]
    candidates = candidates[(candidates > 2) & (e % candidates != 0)]
    gaps = e-candidates
    least = owners[gaps//2]
    use = least >= rough
    smaller = least[use]
    larger = gaps[use]//smaller
    ok = (smaller < larger) & (owners[larger//2] == 0)
    edges = [(int(a), int(q), int(r)) for a, q, r in zip(candidates[use][ok], smaller[ok], larger[ok])]

    @lru_cache(maxsize=None)
    def strikes(x):
        g = e-x
        return frozenset(p for p in factorization(g, owners) if p*p <= g)

    split = both_fail = coherent = 0
    choices = Counter()
    for a, q, r in edges:
        sq, sr = strikes(q), strikes(r)
        coherent += (not sq or not sr)
        both_fail += bool(sq and sr)
        split += bool(sq and sr and sq.isdisjoint(sr))
        assert a+q*r == e and not owners[a//2]
        # A practical shape filter, kept separate from the asymptotic exponents.
        if q**5 <= e**2 and r*r > e:
            choices[r] += 1
    assert both_fail+coherent == len(edges)
    max_q = max((q for _, q, r in edges if q**5 <= e**2 and r*r > e), default=0)
    assert max(choices.values(), default=0) <= primes.searchsorted(max_q, side="right")
    xs = set(choices)
    top = {r for r in xs if all(p <= h for p in strikes(r))}
    kept = {r for r in top if all(v == 1 or p**v <= max_power
                                  for p, v in factorization(e-r, owners).items())}
    losses = {r: int(owners[(e-r)//2]) for r in kept if owners[(e-r)//2]}
    winners = kept-losses.keys()
    fibers = Counter(losses.values())
    assert all(p == min(strikes(r)) and p <= h and e % p for r, p in losses.items())
    # Charge all strikes of two selected owners, then compare the remaining losing
    # addresses with their actual first-owner fibers. Prime transfers clear both.
    forbidden = [p for p, _ in sorted(fibers.items(), key=lambda item: (-item[1], item[0])) if p >= 17][:2]
    remaining = {r for r in kept if strikes(r).isdisjoint(forbidden)}
    assert winners <= remaining
    threshold = max(2, (max(fibers.values(), default=0)+1)//2)
    heavy = {p for p, count in fibers.items() if count >= threshold}
    light = {r for r in losses if strikes(r).isdisjoint(heavy)}
    assert len(light) <= (len(fibers)-len(heavy))*(threshold-1)
    # Exact LPF spacing within this physical bank can be sharper than its full diameter.
    for p in fibers:
        group = [r for r, owner in losses.items() if owner == p]
        assert all(r % p == e % p for r in group)
        assert len(group) <= (max(group)-min(group))//p+1
    first_coherent = next(((a, q, r, x, e-x) for a, q, r in edges for x in (q, r) if not strikes(x)), ())
    first_gpf = next(((a, q, r, e-r) for a, q, r in edges if q**5 <= e**2 and r in winners), ())
    return dict(E=e, rail=e%12, W=w, window=window, lo=lo, hi=hi, rough=rough,
                direct_prime_inputs=len(candidates), direct_pairs=int((least == 0).sum()), rows=len(edges),
                coherent_rows=coherent, both_fail=both_fail, split_owner_rows=split,
                large_gpf_rows=sum(choices.values()), large_gpf_inputs=len(xs), after_top=len(top),
                after_power=len(kept), winning_gpfs=len(winners), lpf_count=len(fibers),
                max_lpf_load=max(fibers.values(), default=0), heavy_threshold=threshold,
                heavy_reciprocal=str(sum((Fraction(1, p) for p in heavy), Fraction())),
                losing_after_heavy=len(light), forbidden=" ".join(map(str, forbidden)),
                after_forbidden=len(remaining), witness_a_q_r_x_h=" ".join(map(str, first_coherent)),
                gpf_witness_a_q_r_h=" ".join(map(str, first_gpf)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--windows", type=Path, required=True)
    parser.add_argument("--stages", type=Path, required=True)
    parser.add_argument("--band", type=Path, required=True)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if len({path.resolve() for path in (args.windows, args.stages, args.band)}) != 3:
        parser.error("Choose separate output paths.")
    ceiling = max(anchor for anchor, _ in BLOCKS)+60
    owners = upper_owners(0, ceiling, primes_through(isqrt(ceiling)))
    primes = 1+2*np.flatnonzero(owners == 0)
    primes[0] = 2
    onset_controls()
    quadratic_sieve_controls(owners)
    windows, stages, receipts, clocks = [], [], [], {}
    for template in TEMPLATES:
        rows, clock, receipt = promote(*template, owners)
        stages.extend(rows)
        clocks.update(clock)
        receipts.extend(receipt)
    for base, w in BLOCKS:
        for e in range(base, base+60, 2):
            cut = e//(2*w)*w
            for window, lo, hi in (("extremis", 3, w), ("mid_left", cut-w, cut),
                                   ("mid_right", cut, cut+w), ("mid_union", cut-w, cut+w)):
                windows.append(measure(e, w, window, lo, hi, owners, primes))
    if args.native:
        native_receipts(receipts, clocks)
    write_csv(args.windows, windows)
    write_csv(args.stages, stages)
    bands = contiguous_band(owners, primes)
    write_csv(args.band, bands)
    print(f"{len(windows)} windows, {len(stages)} stage records and {sum(b['targets'] for b in bands)} band targets")


if __name__ == "__main__":
    main()
