"""Replay shallow void deposits on full square shells and check the reduced FTDM owner rows."""

import argparse
import csv
import importlib.util
from array import array
from bisect import bisect_right
from collections import Counter
from math import gcd, isqrt, prod
from pathlib import Path


PROJECT = Path(__file__).resolve().parents[2]
PACKAGE = PROJECT / "research" / "5UP_ShallowVoid_Sequence_v2_3_Package"
RAILS = (1, 5, 7, 11)
PRODUCT_RAIL = (11, 1, 7, 5, 7, 1)
COFACTOR_CUTOFFS = (7, 11, 13, 17, 31, 47)


def wave_primes(limit):
    spec = importlib.util.spec_from_file_location(
        "void_source", PACKAGE / "5UP_FirstIncidence_ExactOwner_Research_v1.py"
    )
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.wave_primes_through(limit)


def least_factors(high):
    factors = array("I", [0]) * (high + 1)
    for p in range(2, isqrt(high) + 1):
        if factors[p]:
            continue
        for n in range(p * p, high + 1, p):
            if not factors[n]:
                factors[n] = p
    return factors  # Zero denotes a prime for n >= 2.


def cube_floor(n):
    lo, hi = 0, 1
    while hi**3 <= n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def odd_shell(s):
    return range(s*s + 1 + s%2, (s+1)**2, 2)


def stage_owners(s, primes):
    """Deposit only at the first source. The prime's own birth coordinate stays open."""
    low, high = s*s + 1, (s+1)**2 - 1
    deposits = {}
    for q in primes[1:bisect_right(primes, s)]:
        first = max(q*q, ((low+q-1)//q)*q)
        if first % 2 == 0:
            first += q
        for n in range(first, high+1, 2*q):
            deposits.setdefault(n, q)
    return deposits


def audit_shell(s, primes, prime_set, factors):
    high = (s+1)**2 - 1
    z = max(3, cube_floor(high))
    rho, first = (11 if s%6 < 3 else 5), 6-s%3
    odds = odd_shell(s)
    assert len(odds) == s and high < (z+1)**3
    deaths = stage_owners(s, primes)
    assert all(deaths.get(n, 0) == factors[n] for n in odds)
    prefix = [n for n in odds if deaths.get(n, 8) > 7]
    shallow = [n for n in prefix if deaths.get(n) in (11, 13)]
    selected = [n for n in odds if n%12 == rho]
    rough = {n for n in selected if n not in deaths or deaths[n] > z}
    actual_primes = {n for n in selected if not factors[n]}
    expected = {n: factors[n] for n in rough if factors[n]}
    replayed = {}
    eligible = primes[bisect_right(primes, z):bisect_right(primes, s)]
    eliminated, raw = 0, 0
    cofactor_deposits = Counter()
    small_primes = primes[:bisect_right(primes, COFACTOR_CUTOFFS[-1])]
    for q in eligible:
        j = s - q
        if 2*q*first > j*j+2*s:
            eliminated += 1
            continue
        lower, upper = j*j//(2*q)+1, (j*j+2*s)//(2*q)
        start = lower + (first-lower)%6
        offsets = range(start, upper+1, 6)
        if s <= 6*q:
            assert len(offsets) <= 1
        for m in offsets:
            r = 2*(s+m)-q
            n = q*r
            assert n in odds and n%12 == rho and r > s and m >= first
            raw += 1
            first_hit = next((d for d in small_primes if d < r and r%d == 0), None)
            if first_hit is not None:
                cofactor_deposits[first_hit] += 1
            if r in prime_set:
                assert n not in replayed
                replayed[n] = q
    assert replayed == expected and rough.difference(replayed) == actual_primes
    budgets = {
        v: raw-sum(count for d, count in cofactor_deposits.items() if d <= v)
        for v in COFACTOR_CUTOFFS
    }
    assert len(replayed) <= min(budgets.values()) <= max(budgets.values()) <= raw
    assert len(rough) - len(replayed) == len(actual_primes)
    return dict(s=s, rail=rho, first_offset=first, cube_cutoff=z, odd_slots=len(odds),
                prefix_voids_210=len(prefix), selected_prefix_210=sum(n%12 == rho for n in prefix),
                shallow_11_13=len(shallow),
                full_shell_primes=s-len(deaths)+int(s == 1), selected_slots=len(selected),
                selected_rough=len(rough), eligible_owners=len(eligible),
                cutoff_excluded_owners=eliminated, raw_offset_count=raw,
                **{f"cofactor_budget_{v}": count for v, count in budgets.items()},
                selected_deposits=len(replayed),
                selected_primes=len(actual_primes), first_selected_prime=min(actual_primes, default=0))


def check_transport(wheel, last):
    phi = sum(gcd(n, wheel) == 1 for n in range(wheel))
    for s in range(4, last+1):
        source, target = odd_shell(s), odd_shell(s+wheel)
        delta = wheel*(2*s+wheel)
        assert target.start == source.start + delta and delta%12 == 0
        retained = [n+delta for n in source if gcd(n, wheel) == 1]
        assert retained == [n for n in target[:s] if gcd(n, wheel) == 1]
        extra = Counter(n%12 for n in target[s:] if gcd(n, wheel) == 1)
        assert extra == {r: phi//2 for r in RAILS} and extra.total() == 2*phi
    return phi//2


def probe_shell(s, primes):
    """Stress a single distant shell using its physical divisor phases and cofactor quotients."""
    high, z = (s+1)**2-1, cube_floor((s+1)**2-1)
    rho, first = (11 if s%6 < 3 else 5), 6-s%3
    base = s*s+1 + (rho-s*s-1)%12
    count = (high-base)//12+1
    open_slots = bytearray([1])*count
    budgets = {v: 0 for v in COFACTOR_CUTOFFS}
    moduli = {v: prod(primes[:bisect_right(primes, v)]) for v in COFACTOR_CUTOFFS}
    rough = count
    last_head = primes[bisect_right(primes, z)-1]
    for q in primes[2:bisect_right(primes, s)]:
        phase = (-base*pow(12, -1, q))%q
        if phase < count:
            hits = 1+(count-1-phase)//q
            open_slots[phase::q] = bytes(hits)
        if q == last_head:
            rough = sum(open_slots)
        if q <= z:
            continue
        j = s-q
        low, top = j*j//(2*q)+1, (j*j+2*s)//(2*q)
        for m in range(low+(first-low)%6, top+1, 6):
            r = 2*(s+m)-q
            for v, modulus in moduli.items():
                if gcd(r, modulus) != 1:
                    break
                budgets[v] += 1
    left = sum(open_slots)
    assert rough-left <= min(budgets.values())
    winner = base+12*open_slots.index(1) if left else 0
    if winner:
        assert all(winner%d for d in range(2, isqrt(winner)+1))
    return dict(s=s, rail=rho, cube_cutoff=z, selected_rough=rough, selected_primes=left,
                first_selected_prime=winner, **{f"cofactor_budget_{v}": n for v, n in budgets.items()})


def check_archived_gap_phases():
    research = PROJECT / "research"
    archive = research / "rank2_spatial_gap_bound"
    sources = (archive / "v07_first_incidence_all_gaps.csv", archive / "v07_high_scale_first_incidence.csv",
               research / "5UP_Primorial_Wave_FirstIncidence_Research_v1_Package" / "v08_gate1_w210_all_gaps.csv")
    for path in sources:
        advances = Counter()
        with path.open() as handle:
            for row in csv.DictReader(handle):
                p, g = int(row["first_incidence_p1"]), int(row["gap_g"])
                a, b = isqrt(p), isqrt(p+g)
                if "p2" in row:
                    assert p+g == int(row["p2"])
                assert (b-a <= 1) == (p+g < (a+2)**2) == (g + (p-a*a) < 4*a+4)
                advances[b-a] += 1
        print(path.stem, "square boundaries crossed", dict(sorted(advances.items())))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--max-shell", type=int, default=4096)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--probe-out", type=Path, help="Also test the fixed distant shell indices through 1,000,000.")
    args = cli.parse_args()
    if args.max_shell < 4:
        cli.error("--max-shell must be at least 4 for the prefix transport audit")
    for q in RAILS:
        for r in RAILS:
            assert q*r%12 == PRODUCT_RAIL[((q+r)//2)%6]
    high = (args.max_shell+1)**2-1
    factors = least_factors(high)
    primes = wave_primes((cube_floor(high)+1)**2)
    assert primes == [n for n in range(2, (cube_floor(high)+1)**2+1) if not factors[n]]
    prime_set = set(primes)
    rows = [audit_shell(s, primes, prime_set, factors) for s in range(1, args.max_shell+1)]
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    print("Shells", len(rows), "chosen rail empty at", [r["s"] for r in rows if not r["selected_primes"]])
    large = [r for r in rows if r["s"] >= 33]
    if large:
        print("Minimum chosen-rail primes after native prefix", min(r["selected_primes"] for r in large))
    for key in ("full_shell_primes", "eligible_owners", "cutoff_excluded_owners", "selected_rough",
                "selected_deposits", "selected_primes"):
        print(key, sum(r[key] for r in rows))
    for key in ("raw_offset_count", *(f"cofactor_budget_{v}" for v in COFACTOR_CUTOFFS)):
        misses = [r["s"] for r in rows if r["selected_rough"] <= r[key]]
        print(key, "budget failures through 2048", sum(s <= 2048 for s in misses),
              "above 2048", sum(s > 2048 for s in misses), "first", misses[:15], "last", misses[-5:])
    drops = []
    for old, new in zip(rows[3:], rows[213:]):
        assert new["s"] == old["s"]+210 and new["rail"] == old["rail"]
        assert new["selected_prefix_210"] == old["selected_prefix_210"]+24
        extra_deaths = (new["selected_prefix_210"]-new["selected_primes"]
                        - old["selected_prefix_210"]+old["selected_primes"])
        assert new["selected_primes"]-old["selected_primes"] == 24-extra_deaths
        if extra_deaths > 24:
            drops.append((extra_deaths, old["s"], new["s"], old["selected_primes"], new["selected_primes"]))
    print("Nonmonotone 210 steps", len(drops), "first", drops[:1], "largest losses", sorted(drops, reverse=True)[:2])
    for wheel in (6, 30, 210, 2310):
        print("Index step", wheel, "per-rail gain", check_transport(wheel, min(args.max_shell, 512)))
    check_archived_gap_phases()
    if args.probe_out:
        indices = (4_096, 10_000, 50_000, 100_000, 500_000, 1_000_000)
        sources = wave_primes(max(indices))
        probes = [probe_shell(s, sources) for s in indices]
        if args.max_shell >= indices[0]:
            assert all(rows[indices[0]-1][key] == val for key, val in probes[0].items())
        args.probe_out.parent.mkdir(parents=True, exist_ok=True)
        with args.probe_out.open("w", newline="") as handle:
            writer = csv.DictWriter(handle, fieldnames=probes[0])
            writer.writeheader()
            writer.writerows(probes)
        for row in probes:
            print("Probe", row)


if __name__ == "__main__":
    main()
