"""Replay clipped bilateral P(n+1) windows, including every prime-power clock."""

import argparse
import csv
from array import array
from collections import Counter
from decimal import Decimal, Inexact, MAX_EMAX, MAX_PREC, localcontext
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path


def trial_factors(n):
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        factors[n] = 1
    return factors


def species(factors):
    """Return the exclusive Fine-14 and the presence-based Coarse-9 labels."""
    values = factors.values()
    k = sum(e == 1 for e in values)
    even = sum(e % 2 == 0 for e in values)
    cubes = sum(e >= 3 and e % 2 == 1 for e in values)
    shared = sum(e >= 5 and e % 2 == 1 for e in values)
    if not factors:
        return "UNIT", "PS_UNIT"
    if not even and not cubes:
        return ("P_A", "PS_PA") if k == 1 else ("P_B", "PS_PB")
    channels = [name for name, present in (("P", k), ("SQ", even), ("C", cubes)) if present]
    pseudo = [name for name, present in (("P", k), ("SQ", even + shared), ("C", cubes)) if present]
    if channels == ["SQ"]:
        exact = "SQ_SQ" if even > 1 else ("SQ_A" if 2 in values else "SQ_B")
    elif channels == ["C"]:
        if cubes > 1:
            exact = "C_C"
        else:
            exact = {3: "C_A", 5: "SQ_A_C_A"}.get(next(iter(values)), "SQ_B_C_A")
    else:
        exact = "_".join(channels)
    return exact, "PS_" + "_".join(pseudo)


def decode_track(offset, step, first, stop, primes, ceiling):
    """Decode offset + step*j for first <= j < stop, on a unit primorial track."""
    factors = [{} for _ in range(first, stop)]
    for q in primes:
        if step % q == 0:
            assert offset % q
            continue
        power, depth = q, 1
        while power <= ceiling:
            phase = -offset * pow(step, -1, power) % power
            start = first + (phase - first) % power
            for j in range(start, stop, power):
                factors[j - first][q] = depth
            power *= q
            depth += 1
    for j, found in enumerate(factors, first):
        n = offset + step * j
        remaining = n // prod(p ** e for p, e in found.items())
        if remaining > 1:
            # At most one prime above sqrt(ceiling) can remain, at depth one.
            assert remaining > isqrt(ceiling)
            found[remaining] = 1
        assert found == trial_factors(n)
    return factors


def cofactor_budget(target, primes, *, first=None, rough_prime=None):
    """Count product strikes using only the prefix and the smaller cofactor table."""
    if first is None:
        first = isqrt(target) + 1
    ceiling = target - first
    b = rough_prime if rough_prime is not None else next(q for q in primes if q ** 3 > ceiling)
    assert ceiling < b ** 3
    primorial = prod(q for q in primes if q < b)
    carrier = {p for p in range(first, target // 2 + 1)
               if gcd(p, primorial) == 1 and gcd(target - p, primorial) == 1}
    cofactors = [r for r in range(b, ceiling // b + 1) if trial_factors(r) == {r: 1}]
    strikes = []
    for q in primes:
        if q < b:
            continue
        for r in cofactors:
            n = q * r
            if n > ceiling:
                break
            if r >= q and min(n, target - n) in carrier:
                strikes.append(min(n, target - n))
    return len(carrier), len(strikes), len(carrier.difference(strikes))


def totient_table(limit):
    phi = array("L", range(limit + 1))
    for p in range(2, limit + 1):
        if phi[p] == p:
            for n in range(p, limit + 1, p):
                phi[n] -= phi[n] // p
    return phi


def rectangle_budget(target, primes, phi):
    """One-sided supply and integer charges from square areas and Euler deficits."""
    first = isqrt(target) + 1
    b = next(q for q in primes if q ** 3 > target - first)
    wheel = prod(q for q in primes if q < b)
    supply = charge = 0
    for p in range(first, target // 2 + 1):
        y = target - p
        if phi[p] != p - 1 or gcd(y, wheel) != 1:
            continue
        supply += 1
        side = isqrt(y)
        cost = side - 1 if side * side == y else isqrt(4 * y) - 1
        charge += (y - 1 - phi[y]) // cost
    return supply, charge


def audit_minima(csv_path):
    with open(csv_path, newline="") as file:
        rows = [row for row in csv.DictReader(file) if row["tag"] == "OctaveDensityMin"]
    phi = totient_table(max((int(row["E"]) for row in rows), default=0))
    for row in rows:
        target = int(row["E"])
        primes = [q for q in range(2, isqrt(target) + 1) if trial_factors(q) == {q: 1}]
        supply, strikes, survived = cofactor_budget(target, primes)
        sources, charge = rectangle_budget(target, primes, phi)
        mur = int(row["G_ge7"])
        assert max(supply - strikes, sources - charge) <= survived <= mur
        print(f"E={target} supply={supply} strikes={strikes} floor={supply-strikes} "
              f"prime_sources={sources} rectangle_charge={charge} rectangle_floor={sources-charge} "
              f"placed={survived} MUR_ge7={mur}")


def octave_floor(lo, hi):
    """Evaluate the signed cofactor bound for each even E in a common cube-screened window."""
    first = max(7, isqrt(hi) + 1)
    ceiling = hi - first
    owners = [p for p in range(2, isqrt(hi) + 1) if trial_factors(p) == {p: 1}]
    b = next(p for p in owners if p ** 3 > ceiling)
    # Position k represents 2*k+1. Sieve only by primes below b.
    size = (ceiling + 1) // 2
    rough = bytearray([1]) * size
    rough[:first // 2] = bytes(first // 2)
    for p in owners:
        if 2 < p < b:
            start = p // 2
            rough[start::p] = bytes(len(range(start, size, p)))
    hits = bytearray(size)
    cofactors = [r for r in range(b, ceiling // b + 1) if trial_factors(r) == {r: 1}]
    for i, d in enumerate(cofactors):
        if d * d > ceiling:
            break
        for j in range(i, len(cofactors)):
            n = d * cofactors[j]
            if n > ceiling:
                break
            if n >= first:
                assert rough[n // 2] and not hits[n // 2]
                hits[n // 2] = 1
    # Packed exact integer products implement convolution. Each coefficient
    # is at most size, so the fixed-width fields never carry into a neighbor.
    width = len(str(size))
    digits = [b"0" * width, b"0" * (width - 1) + b"1"]

    def pack(mask):
        return Decimal(b"".join(map(digits.__getitem__, reversed(mask))).decode("ascii"))

    with localcontext() as ctx:
        ctx.prec, ctx.Emax, ctx.traps[Inexact] = MAX_PREC, MAX_EMAX, True
        R, C = pack(rough), pack(hits)
        length = width * (2 * size - 1)
        pairs = format(R * R, "f").zfill(length)
        strikes = format(R * C, "f").zfill(length)
    worst, failures = None, 0
    for E in range(lo, hi + 1, 2):
        # The coefficient of index E/2-1 enumerates ordered endpoints.
        stop = length - width * (E // 2 - 1)
        field = slice(stop - width, stop)
        midpoint = E // 2
        diagonal = rough[midpoint // 2] if midpoint % 2 else 0
        ordered = int(pairs[field])
        assert (ordered + diagonal) % 2 == 0
        supply = (ordered + diagonal) // 2
        # C*R counts one per physical composite hit, including a diagonal once.
        cap = int(strikes[field])
        if E <= 2000:
            assert cofactor_budget(E, owners, first=first, rough_prime=b)[:2] == (supply, cap)
        floor = supply - cap
        failures += floor <= 0
        if worst is None or floor < worst[0]:
            worst = (floor, E, supply, cap)
    floor, target, supply, cap = worst
    assert cofactor_budget(target, owners, first=first, rough_prime=b)[:2] == (supply, cap)
    print(f"[{lo},{hi}] lower={first} b={b} nonpositive={failures} "
          f"minimum={floor} at E={target} supply={supply} strikes={cap}")
    return failures


def sweep_octaves(limit):
    if limit < 28 or limit % 2:
        raise ValueError("the sweep limit must be even and at least 28")
    lo = 28
    failures = 0
    while lo <= limit:
        hi = min(1 << (lo - 1).bit_length(), limit)
        failures += octave_floor(lo, hi)
        lo = hi + 2
    print(f"Even targets checked={(limit-28)//2+1} nonpositive={failures}")


def mur_count(target):
    """Evaluate the five terms on the high MUR radii, including the diagonal."""
    root = isqrt(target)
    slots = incidences = prime_self = repeat_hits = both_composite = 0
    secant_semiprimes = 0
    for p in range(7, target // 2 + 1):
        u = target - p
        if gcd(p, 6) != 1 or gcd(u, 6) != 1:
            continue
        slots += 1
        signatures = trial_factors(p), trial_factors(u)
        multiplicities = [sum(f.values()) for f in signatures]
        secant_semiprimes += sum(multiplicities) == 2
        both_composite += min(multiplicities) > 1
        for signature, omega in zip(signatures, multiplicities, strict=True):
            hits = sum(5 <= q <= root for q in signature)
            incidences += hits
            if omega == 1:
                prime_self += hits
            else:
                assert hits >= 1
                repeat_hits += hits - 1
    winners = slots + prime_self + repeat_hits + both_composite - incidences
    assert winners == secant_semiprimes
    return winners


def replay(target, expected_losses):
    wheel = 30
    root = isqrt(target)
    primes = [q for q in range(2, root + 1) if trial_factors(q) == {q: 1}]
    last = primes[-1]
    exact, pseudo = Counter(), Counter()
    before = after = 0
    losses = set()
    for a in range(wheel):
        if gcd(a, wheel) != 1 or gcd(target - a, wheel) != 1:
            continue
        first = (root - a) // wheel + 1
        stop = (target // 2 - a) // wheel + 1
        lower = decode_track(a, wheel, first, stop, primes, target)
        upper = decode_track(target - a, -wheel, first, stop, primes, target)
        for j, (lo, hi) in enumerate(zip(lower, upper, strict=True), first):
            low, low_pseudo = species(lo)
            high, high_pseudo = species(hi)
            exact[low, high] += 1
            pseudo[low_pseudo, high_pseudo] += 1
            if min(lo) < last or min(hi) < last:
                continue
            before += 1
            if low == high == "P_A":
                after += 1
            else:
                p = a + wheel * j
                losses.add((p, target - p))
    assert exact.total() == pseudo.total()
    assert losses == expected_losses
    assert before - after == len(losses) and after == exact["P_A", "P_A"]
    supply, cap, survived = cofactor_budget(target, primes)
    assert supply > cap and survived == after
    mur = mur_count(target)
    assert supply - cap <= after <= mur
    print(f"E={target} positions={exact.total()} Fine14_cells={len(exact)} "
          f"Coarse9_cells={len(pseudo)} pre_{last}={before} PP={after} losses={sorted(losses)} "
          f"cubic_supply={supply} product_strikes={cap} certified_floor={supply-cap} MUR_ge7={mur}")


def audit_residual_envelope(limit):
    """Replay the six-rail study's strict envelope, including its right-edge cutoff."""
    if limit < 28 or limit % 2:
        raise ValueError("the envelope needs an even ceiling of at least 28")
    study_path = Path(__file__).resolve().parents[3] / "Python" / "research_isolate_mod12_minima.py"
    study = run_path(str(study_path))
    spf = study["build_odd_spf"](limit)
    rails = study["build_rail_masks"](limit, spf)
    count_pairs = study["exact_witnesses_and_chords"]
    cutoff = limit - max(2048, limit // 64)
    minimum = None
    dispositions = Counter()
    residuals_above_prefix = Counter()

    def is_prime(n):
        return n == 2 or (n > 2 and n % 2 == 1 and spf[n >> 1] == n)

    for target in range(limit, 27, -2):
        pairs, _ = count_pairs(target, rails)
        if minimum is not None and pairs >= minimum:
            continue
        minimum = pairs
        if target > cutoff:
            continue
        if is_prime(target // 2):
            dispositions["prime midpoint"] += 1
        elif is_prime(target - 3):
            dispositions["prime complement of 3"] += 1
        else:
            dispositions["residual"] += 1
            if target > 60060:
                core = study["classify_even_core"](target, spf)["core_species"]
                residuals_above_prefix[core, target % 12] += 1
    print(f"Interior cutoff {cutoff}, envelope targets {dispositions.total()}")
    for label, count in sorted(dispositions.items()):
        print(f"{label} = {count}")
    print(f"Residual envelope targets above 60,060 = {residuals_above_prefix.total()}")
    for (core, rail), count in sorted(residuals_above_prefix.items()):
        print(f"  {core} E_{rail} = {count}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--minima-csv", help="compare cofactor floors on the recorded octave minima")
    parser.add_argument("--sweep-limit", type=int, help="check every even target from 28 to this ceiling")
    parser.add_argument("--residual-envelope", type=int, metavar="LIMIT",
                        help="split the reference study's lower envelope by immediate Goldbach cases")
    args = parser.parse_args()
    if args.minima_csv:
        audit_minima(args.minima_csv)
    if args.sweep_limit is not None:
        sweep_octaves(args.sweep_limit)
    if args.residual_envelope is not None:
        audit_residual_envelope(args.residual_envelope)
    if not args.minima_csv and args.sweep_limit is None and args.residual_envelope is None:
        replay(60068, {(1987, 58081)})
        replay(60732, set())
        replay(60768, {(2687, 58081), (277, 60491)})
