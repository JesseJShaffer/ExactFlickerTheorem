"""Recover two rail-8 coefficients from independent physical endpoint moments."""

import argparse
from collections import Counter
import csv
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import numpy as np

from audit_goldbach_half_root_family import BASE, STEP, Endpoint, head_mask, write_csv
from audit_goldbach_offset_cofactors import primes_through
from audit_goldbach_primorial_continuation import species, trial_factors


W = 510510
CHUNK = 1 << 17


def odd_prime_window(lo, hi, sources):
    """Independent segmented Eratosthenes on all odd addresses of [lo,hi)."""
    assert lo % 2 == hi % 2 == 0
    flags = np.ones((hi-lo)//2, dtype=np.bool_)
    for p in sources:
        if p == 2:
            continue
        n = max(p*p, ((lo+p-1)//p)*p)
        if n % 2 == 0:
            n += p
        flags[(n-lo-1)//2::p] = False
    return flags


def endpoint_moments(x, modulus, residue, low, high, stride=6):
    """Fold each side separately. Only its count and address sum enter the product."""
    assert modulus % stride == 0 and x % modulus == 0 and (residue-2) % stride == 0
    copies, slots = x//modulus, modulus//stride
    mass = moment = 0
    for start in range(0, slots, CHUNK):
        j = np.arange(start, min(start+CHUNK, slots), dtype=np.int64)
        mirror = ((residue-2)//stride-j) % slots
        lc, uc, ls, us = (np.zeros(len(j), dtype=np.int64) for _ in range(4))
        for copy in range(copies):
            left = low[copy*slots+j]
            upper = high[copy*slots+mirror]
            lc += left
            uc += upper
            ls += left*(x+copy*modulus+stride*j+1)
            us += upper*(8*x+copy*modulus+stride*mirror+1)
        mass += int(np.sum(lc*uc))
        moment += int(np.sum(ls*uc+us*lc))
    return mass, moment


def reflected_count(e, x, low, high):
    """Read the two odd-integer sieve windows at the physical sum e."""
    first = max(x+1, e-(9*x-1))
    last = min(2*x-1, e-(8*x+1))
    assert first % 2 == last % 2 == 1
    if last < first:
        return 0
    lower = low[(first-x-1)//2:(last-x-1)//2+1]
    upper = high[(e-last-8*x-1)//2:(e-first-8*x-1)//2+1][::-1]
    return sum(int(np.count_nonzero(lower[i:i+CHUNK] & upper[i:i+CHUNK]))
               for i in range(0, len(lower), CHUNK))


def measure(k, previous):
    x = k*STEP
    sources = primes_through(isqrt(9*x-1))
    masks = []
    reference = []
    for origin in (x, 8*x):
        endpoint = Endpoint(origin+1, 6, x//6)
        masks.append(head_mask((endpoint,), sources, isqrt(origin+x-1)))
        reference.append(odd_prime_window(origin, origin+x, sources))
        assert np.array_equal(masks[-1], reference[-1][::3])
    low, high = masks
    ref_low, ref_high = reference
    coarse_mass, coarse_moment = endpoint_moments(x, STEP, BASE, low, high)
    rows = []
    for r in range(k):
        c = BASE+STEP*r
        e = 9*x+c
        mass, moment = endpoint_moments(x, x, c, low, high)
        high_count, remainder = divmod(moment-e*mass, x)
        assert remainder == 0 and 0 <= high_count <= mass
        for offset, count in enumerate((mass-high_count, high_count)):
            target = e+offset*x
            t, remainder = divmod(target-BASE, STEP)
            assert remainder == 0 and t % k == r
            assert 2*x <= W*(37*t//2) and 4*W < x
            assert count == reflected_count(target, x, ref_low, ref_high)
            if t in previous:
                assert count <= previous[t]
            rows.append(dict(k=k, X=x, index_phase=r, t=t, E=target, upper_coefficient=offset,
                             coarse_mass=coarse_mass, coarse_moment=coarse_moment,
                             phase_mass=mass, phase_moment=moment, pairs=count))
    assert sum(row["pairs"] for row in rows) == coarse_mass
    assert sum(row["E"]*row["pairs"] for row in rows) == coarse_moment
    print(f"k={k}, mass={coarse_mass}, coefficient range "
          f'{min(row["pairs"] for row in rows)}..{max(row["pairs"] for row in rows)}', flush=True)
    return sorted(rows, key=lambda row: row["t"])


def centered_target(target, width, selection):
    x = width*(target//(10*width))
    c = target-10*x
    assert 0 <= c < min(x, 10*width)
    if target >= 200*width:
        assert 2*c < x
    sources = primes_through(isqrt(9*x-1))
    masks, reference = [], []
    for origin in (x, 8*x):
        mask = np.zeros(x//2, dtype=np.bool_)
        # In these bands every address is above 3. Its 3-channel removes the nonunit lane.
        for lane in (1, 5):
            endpoint = Endpoint(origin+lane, 6, x//6)
            mask[(lane-1)//2::3] = head_mask((endpoint,), sources, isqrt(origin+x-1))
        masks.append(mask)
        reference.append(odd_prime_window(origin, origin+x, sources))
        assert np.array_equal(mask, reference[-1])
    mass, moment = endpoint_moments(x, x, c, *masks, stride=2)
    count, remainder = divmod(moment-(9*x+c)*mass, x)
    assert remainder == 0 and 0 <= count <= mass
    assert count == reflected_count(target, x, *reference)
    assert mass-count == reflected_count(target-x, x, *reference)
    return dict(selection=selection, E=target, rail=target%12, W=width, X=x, c=c,
                eligible_odd=(x-c)//2, phase_mass=mass, phase_moment=moment,
                other_pairs=mass-count, pairs=count)


def first_centered_witnesses():
    sources = primes_through(isqrt(BASE+128*STEP))

    def prime_here(n):
        if n < 2:
            return False
        for q in sources:
            if q*q > n:
                return True
            if n % q == 0:
                return False
        return n >= 2

    rows = []
    for t in range(1, 129):
        e = BASE+STEP*t
        w = 30030 if t <= 2 else W
        x = w*(e//(10*w))
        c = e-10*x
        assert e >= 200*w and 2*c < x
        for offset, a in enumerate(range(x+c+1, 2*x, 2)):
            g = e-a
            if prime_here(a) and prime_here(g):
                assert 8*x <= g < 9*x
                rows.append(dict(t=t, E=e, W=w, X=x, c=c, odd_offset=offset, lower=a, upper=g))
                break
        else:
            raise ValueError(f"No centered witness at family index {t}")
    return rows


def six_rail_caps(large_targets):
    units = [sum(gcd(i, 6) == gcd(c-i, 6) == 1 for i in range(c+1)) for c in range(60)]
    caps = [max(units[r::12]) for r in range(0, 12, 2)]
    assert caps == [16, 9, 8, 18, 10, 9]
    rows = []

    def record(e, c, mass, pairs, selection):
        cap = caps[e%12//2]
        assert c == e%60 and mass-pairs <= units[c] <= cap
        rows.append(dict(selection=selection, E=e, rail=e%12, X=e//60*6, c=c, phase_mass=mass,
                         unit_slots=units[c], rail_cap=cap, competing_pairs=mass-pairs,
                         pairs=pairs, mass_minus_cap=mass-cap))

    flags = odd_prime_window(0, 7200, primes_through(isqrt(7200)))
    flags[0] = False
    for e in range(1200, 7200, 2):
        x, c = 6*(e//60), e%60
        lo, hi = flags[x//2:x], flags[4*x:9*x//2]
        mass, moment = endpoint_moments(x, x, c, lo, hi, stride=2)
        count = reflected_count(e, x, lo, hi)
        assert moment == (e-x)*mass+x*count
        record(e, c, mass, count, "contiguous")
    for e in large_targets:
        row = centered_target(e, 6, "boundary_or_edge")
        record(e, row["c"], row["phase_mass"], row["pairs"], "boundary_or_edge")
    return rows


def native_species_cells(project):
    program = """import Goldbach.Research.FlickerFTDMTransmission
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission
#eval show IO Unit from do
  for x in [30,210] do
    for origin in [x,8*x] do
      for j in List.range x do
        let n := origin+j
        let s := receive 30 (transmit 30 (n/30) (n%30))
        let fields := [x,n,s.waveQuot,s.waveSlot,s.lpfDivisor,s.lpfCofactor,s.gpfDivisor,s.gpfCofactor,
          s.oscSample.freqR,s.oscSample.amplitudeSq,s.oscSample.phaseCb]
        IO.println <| String.intercalate "," (fields.map toString ++ [reprStr s.species14,reprStr s.pseudo9])
"""
    with TemporaryDirectory() as temp:
        source = Path(temp)/"SpeciesWindows.lean"
        source.write_text(program)
        run = subprocess.run(["lake", "--no-cache", "env", "lean", "-DwarningAsError=true", str(source)],
                             cwd=project, capture_output=True, text=True)
        if run.returncode:
            raise RuntimeError(run.stdout+run.stderr)
    records = {30: {}, 210: {}}
    for line in run.stdout.splitlines():
        fields = line.split(",")
        x, n = map(int, fields[:2])
        factors = trial_factors(n)
        lpf, gpf = min(factors), max(factors)
        r = prod(p for p, e in factors.items() if e == 1)
        c = prod(p for p, e in factors.items() if e >= 3 and e % 2)
        assert list(map(int, fields[2:11])) == [*divmod(n, 30), lpf, n//lpf, gpf, n//gpf, r, n//(r*c**3), c**3]
        fine, pseudo = (label.rsplit(".", 1)[-1] for label in fields[11:])
        assert (fine, pseudo) == species(factors)
        records[x][n] = (fine, pseudo, lpf, gpf)
    for x, samples in records.items():
        assert len(samples) == 2*x
        for c in (0, 2, 4, 6, 8, 10):
            e = 9*x+c
            for field in range(4):
                mass, moment = Counter(), Counter()
                lower = {a%x: (a, samples[a][field]) for a in range(x, 2*x)}
                upper = {g%x: (g, samples[g][field]) for g in range(8*x, 9*x)}
                for b, (a, left) in lower.items():
                    g, right = upper[(c-b)%x]
                    mass[left, right] += 1
                    moment[left, right] += a+g
                for target in (e, e+x):
                    direct = Counter((samples[a][field], samples[target-a][field])
                                     for a in range(x, 2*x) if 8*x <= target-a < 9*x)
                    for cell, total in mass.items():
                        late, rem = divmod(moment[cell]-e*total, x)
                        assert rem == 0 and direct[cell] == (late if target == e+x else total-late)
                    assert direct.keys() <= mass.keys()
    print("480 native endpoint records, all six target residues, exact/pseudo species and LPF/GPF cells", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ledger", required=True, type=Path)
    parser.add_argument("--reference", required=True, type=Path)
    parser.add_argument("--interior-reference", required=True, type=Path)
    parser.add_argument("--centered-ledger", required=True, type=Path)
    parser.add_argument("--witness-ledger", required=True, type=Path)
    parser.add_argument("--cap-ledger", required=True, type=Path)
    parser.add_argument("--lean-project", type=Path)
    args = parser.parse_args()
    paths = [args.ledger, args.centered_ledger, args.witness_ledger, args.cap_ledger,
             args.reference, args.interior_reference]
    if len({p.resolve() for p in paths}) != len(paths):
        parser.error("The ledgers and references require distinct paths.")
    with args.reference.open() as file:
        previous = {int(r["t"]): int(r["square_left_pairs"]) for r in csv.DictReader(file)
                    if r["selection"] == "family"}
    assert STEP == 74*W
    if args.lean_project:
        native_species_cells(args.lean_project)
    rows = [row for k in (1, 2, 3, 4) for row in measure(k, previous)]
    with args.interior_reference.open() as file:
        residual = sorted({int(r["E"]) for r in csv.DictReader(file)})
    assert len(residual) == 18
    centers = [centered_target(e, 2310, "six_rail_boundary_miss") for e in residual]
    centers += [centered_target(BASE+9*k*STEP, W, "family_edge") for k in (1, 2, 3, 4)]
    print(f"Centered windows: {len(centers)}, minimum {min(r['pairs'] for r in centers)}", flush=True)
    write_csv(args.ledger, rows)
    write_csv(args.centered_ledger, centers)
    write_csv(args.witness_ledger, first_centered_witnesses())
    caps = six_rail_caps([row["E"] for row in centers])
    write_csv(args.cap_ledger, caps)
    print("Six-rail constant-cap tests", len(caps), "strict successes", sum(r["mass_minus_cap"] > 0 for r in caps), flush=True)


if __name__ == "__main__":
    main()
