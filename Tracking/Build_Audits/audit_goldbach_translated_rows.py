"""Replay fixed-address donor banks and square-source returns in synchronized 60-cells."""

import argparse
import csv
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import numpy as np

from audit_goldbach_offset_cofactors import primes_through
from audit_goldbach_primorial_continuation import species, trial_factors
from audit_goldbach_progression_moments import odd_prime_window
from audit_goldbach_rail_cells import upper_owners


# k, common scale Y, block stride D, number of positive translations
CASES = ((243, 240, 7, 96), (250, 240, 7, 96), (4096, 3686, 7, 128),
         (200000, 180000, 1, 128), (200001, 180000, 7, 160),
         (629750, 566775, 77, 160))


def check_local_moments():
    for p in primes_through(79)[3:]:
        l = p-1
        for excluded in range(p):
            values = [Fraction(p*sum(a and (e-a) % p != 0 for a in range(p)), l*l)
                      for e in range(p) if e != excluded]
            mean = sum(values)/l
            relative_var = sum(v*v for v in values)/(l*mean**2)-1
            expected = Fraction(l-1, (l*l-l+1)**2) if excluded else 0
            assert relative_var == expected
            assert mean == (1+Fraction(1, l**3) if excluded else 1-Fraction(1, l*l))
            assert relative_var <= Fraction(4, l**3)


def bits(address_flags):
    return int.from_bytes(np.packbits(address_flags, bitorder="little").tobytes(), "little")


def greedy_bank(candidates, full):
    remaining = full
    picked = []
    while remaining and candidates:
        step, supplied = max(candidates, key=lambda item: (remaining & item[1]).bit_count())
        added = supplied & remaining
        if not added:
            break
        picked.append(step)
        remaining ^= added
    return picked, full ^ remaining


def measure(k, y, stride, limit):
    width = 60*stride
    lo, hi = 9*y, 10*y
    ulo, uhi = 60*k-hi, 60*k+60-2*(lo//2)
    keys = primes_through(isqrt(uhi+width*limit))
    lowbase = 2*(lo//2)
    lower = lowbase+1+2*np.flatnonzero(odd_prime_window(lowbase, hi, keys))
    upper = odd_prime_window(ulo, uhi+width*limit, keys)
    owner = upper_owners(ulo, uhi, keys)
    assert np.array_equal(owner == 0, upper[:len(owner)])
    coordinates = ulo+1+2*np.arange(len(owner))
    units = np.gcd(coordinates, width) == 1
    per_offset = []
    used = np.zeros(len(owner), dtype=np.bool_)
    for c in range(0, 60, 2):
        pos = (60*k+c-lower-ulo-1)//2
        assert np.array_equal(coordinates[pos], 60*k+c-lower)
        assert np.all(units[pos[owner[pos] == 0]])  # Every upper prime here exceeds the stride.
        ids = pos[units[pos]]
        used[ids] = True
        per_offset.append(ids)

    addresses = np.flatnonzero(used)
    compressed = np.full(len(owner), -1, dtype=np.int64)
    compressed[addresses] = np.arange(len(addresses))
    counts = np.zeros((limit, 30), dtype=np.int64)
    donors = []
    all_mask = (1 << len(addresses))-1
    degree = np.zeros(len(addresses), dtype=np.int64)
    rich_degree = np.zeros_like(degree)
    full_prefix = rich_prefix = None
    with localcontext() as ctx:
        ctx.prec = 48
        cutoff = Decimal(y)/(2*Decimal(y).ln()**2)
        threshold = int(cutoff)+1
        assert min(cutoff-int(cutoff), threshold-cutoff) > Decimal("1e-30")
    rich_donors = []
    for j in range(1, limit+1):
        offset = width*j//2
        supplied = upper[offset:offset+len(owner)]
        assert not np.any(supplied & ~units)
        hit = supplied[addresses]
        degree += hit
        mask = bits(hit)
        donors.append((j, mask))
        counts[j-1] = [np.count_nonzero(supplied[ids]) for ids in per_offset]
        if full_prefix is None and degree.min() > 0:
            full_prefix = j
        if counts[j-1].min() >= threshold:
            rich_donors.append((j, mask))
            rich_degree += hit
            if rich_prefix is None and rich_degree.min() > 0:
                rich_prefix = j

    rows = []
    for kind, candidates, degrees, prefix in (("all", donors, degree, full_prefix),
                                              ("rich", rich_donors, rich_degree, rich_prefix)):
        picked, covered = greedy_bank(candidates, all_mask)
        expected = bits(degrees != 0)
        assert covered == expected
        union = np.zeros(len(owner), dtype=np.bool_)
        for j in picked:
            shift = width*j//2
            union |= upper[shift:shift+len(owner)]
        assert bits(union[addresses]) == covered
        for c, ids in zip(range(0, 60, 2), per_offset):
            supplied = ids[union[ids]]
            charged = owner[supplied]
            loss = charged[charged > 0]
            hits = np.count_nonzero(charged == 0)
            assert len(supplied) == hits+sum(np.unique(loss, return_counts=True)[1])
            for j in picked:
                delta = width*j
                reread = ids[upper[ids+delta//2] & (owner[ids] != 0)]
                assert np.all(delta % owner[reread] != 0)
            origin = np.count_nonzero(owner[ids] == 0)
            rows.append(dict(k=k, Y=y, even_offset=c, rail=c%12, target=60*k+c,
                             stride=width, candidates_tested=limit, selection=kind,
                             simultaneous_threshold=threshold, eligible_cells=len(candidates),
                             distinct_upper_addresses=len(addresses),
                             common_steps=" ".join(map(str, picked)), bank_size=len(picked),
                             first_full_prefix=prefix, head_rows=len(ids), supplied_rows=len(supplied),
                             min_row_returns=int(degrees[compressed[ids]].min()),
                             target_pairs=int(origin), transferred_pairs=int(hits),
                             proper_owner_losses=len(loss), distinct_LPFs=len(np.unique(loss))))
    return rows


def square_receipts(native_trace, limit=128):
    rows = []
    with native_trace.open() as stream:
        for record in csv.DictReader(stream):
            e, a, g = (int(record[f]) for f in ("E", "lower", "upper"))
            factors = trial_factors(g)
            assert e-a == g and gcd(g, 420) == 1
            assert int(record["LPF"]) == min(factors) and int(record["GPF"]) == max(factors)
            assert tuple(record[s] for s in ("exact_species", "pseudo_species")) == species(factors)
            r = prod(p for p, v in factors.items() if v == 1)
            cube = prod(p**3 for p, v in factors.items() if v >= 3 and v % 2)
            assert (r, g//(r*cube), cube) == tuple(int(record[s]) for s in ("R", "S_squared", "C_cubed"))
            first = {}
            absent = []
            for p in primes_through(isqrt(g)):
                for j in range(1, limit+1):
                    later = g+420*p*j
                    if trial_factors(later) == {later: 1}:
                        first[p] = j
                        break
                else:
                    absent.append(p)
            assert absent == sorted(p for p in factors if p*p <= g)
            assert bool(int(record["prime_pair"])) == (not absent)
            rows.append(dict(E=e, lower=a, upper=g, LPF=min(factors), GPF=max(factors),
                             exact_species=record["exact_species"], pseudo_species=record["pseudo_species"],
                             steps_tested_per_source=limit, missing_sources=" ".join(map(str, absent)),
                             first_returns=" ".join(f"{p}/{j}" for p, j in first.items()),
                             largest_first_step=max(first.values()), prime_pair=int(not absent)))
    assert len(rows) == 16
    return rows


def geometric_owner_pairs():
    for k, width in ((200001, 420), (629750, 4620)):
        for c in range(0, 60, 2):
            e = 60*k+c
            residue = next(d for d in range(1, width) if gcd(d, width) == gcd(e-d, width) == 1)
            for name, start in (("extremis", 3), ("midpoint", e//2-128*width)):
                first = start+(residue-start) % width
                addresses = range(first, first+256*width, width)
                radius = addresses[-1] if name == "extremis" else max(abs(a-e//2) for a in addresses)
                assert radius**10 <= e**9  # Both clips fit strictly inside the cited regions.
                prime_rows = hits = squares = 0
                edge_rows = []
                for a in addresses:
                    if trial_factors(a) != {a: 1}:
                        continue
                    prime_rows += 1
                    g = e-a
                    factors = trial_factors(g)
                    if factors == {g: 1}:
                        hits += 1
                    elif sum(factors.values()) == 2:
                        q, r = min(factors), max(factors)
                        assert q*r == g and q*q <= g and (r*r <= g) == (q == r)
                        if q == r:
                            squares += 1
                        else:
                            edge_rows.append((a, q, r))
                counts = Counter(f for _, q, r in edge_rows for f in (q, r))
                excluded = {p for p, _ in sorted(counts.items(), key=lambda item: (-item[1], item[0]))[:3]}
                available = [(a, q, r) for a, q, r in edge_rows if q not in excluded and r not in excluded]
                used = set()
                matching = []
                for a, q, r in available:
                    if used.isdisjoint((q, r)):
                        matching.append((a, q, r))
                        used.update((q, r))
                assert len(used) == 2*len(matching) and used.isdisjoint(excluded)
                assert all(not used.isdisjoint((q, r)) for _, q, r in available)
                yield dict(target=e, rail=c%12, region=name, wave_width=width, phase=residue,
                           first_address=first, last_address=addresses[-1], slots=len(addresses),
                           prime_inputs=prime_rows, prime_pairs=hits, square_semiprimes=squares,
                           distinct_semiprime_rows=len(edge_rows), excluded_sources=" ".join(map(str,sorted(excluded))),
                           semiprimes_after_exclusion=len(available), disjoint_pairs=len(matching),
                           witnesses=" ".join(f"{a}/{q}/{r}" for a, q, r in matching))


def select_across_windows(records):
    """Choose one disjoint semiprime per window per round, using only published witnesses."""
    for width in sorted({r["wave_width"] for r in records}):
        block = [r for r in records if r["wave_width"] == width]
        assert len(block) == 60 and {r["rail"] for r in block} == set(range(0, 12, 2))
        pools = [[tuple(map(int, edge.split("/"))) for edge in r["witnesses"].split()] for r in block]
        chosen = [[] for _ in block]
        used = set()
        while True:
            proposed = []
            occupied = used.copy()
            order = sorted(range(len(block)), key=lambda i: sum(used.isdisjoint(edge[1:]) for edge in pools[i]))
            for i in order:
                edge = next((edge for edge in pools[i] if occupied.isdisjoint(edge[1:])), None)
                if edge is None:
                    break
                proposed.append((i, edge))
                occupied.update(edge[1:])
            if len(proposed) != len(block):
                break
            used = occupied
            for i, edge in proposed:
                chosen[i].append(edge)
        assert len(used) == 2*sum(map(len, chosen))
        for record, edges in zip(block, chosen):
            record["common_rounds"] = len(edges)
            record["joint_witnesses"] = " ".join(f"{a}/{q}/{r}" for a, q, r in edges)
        print(f"W={width} disjoint semiprimes per window across all 60 windows: {len(chosen[0])}", flush=True)


def write(path, records):
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=records[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(records)


def check_native_pairs():
    cases = ((420, 14606, 2269), (420, 15026, 2269),
             (4620, 37785032, 18481), (4620, 37789652, 18481),
             (4620, 37785032, 5101573), (4620, 37895912, 5101573))
    tuples = ", ".join(f"({w},{e},{a})" for w, e, a in cases)
    program = """import Goldbach.Research.FlickerFTDMTransmission
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
#eval show IO Unit from do
  let cases : List (Nat × Nat × Nat) := [CASES]
  for (w,e,a) in cases do
    let row := pairedRead w e (readTDMBurauState w a)
    for s in [row.1,row.2] do
      let fields := [w,e,a,s.n,s.waveQuot,s.waveSlot,s.lpfDivisor,s.lpfCofactor,
        s.gpfDivisor,s.gpfCofactor,s.oscSample.freqR,s.oscSample.amplitudeSq,s.oscSample.phaseCb]
      IO.println <| String.intercalate "," (fields.map toString ++ [reprStr s.species14, reprStr s.pseudo9])
""".replace("CASES", tuples)
    with TemporaryDirectory() as work:
        path = Path(work)/"TranslatedPairs.lean"
        path.write_text(program)
        run = subprocess.run(["lean", "-DwarningAsError=true", str(path)], capture_output=True, text=True)
        if run.returncode:
            raise RuntimeError(run.stdout+run.stderr)
    pending = {(w, e, a, n) for w, e, a in cases for n in (a, e-a)}
    for line in run.stdout.splitlines():
        fields = line.split(",")
        w, e, a, n = map(int, fields[:4])
        pending.remove((w, e, a, n))
        factors = trial_factors(n)
        lpf, gpf = min(factors), max(factors)
        r = prod(p for p, v in factors.items() if v == 1)
        cube = prod(p**3 for p, v in factors.items() if v >= 3 and v % 2)
        assert list(map(int, fields[4:13])) == [*divmod(n,w), lpf,n//lpf,gpf,n//gpf,r,n//(r*cube),cube]
        assert tuple(f.rsplit(".",1)[-1] for f in fields[13:]) == species(factors)
    assert not pending
    print(f"Native FTDM endpoint records checked: {2*len(cases)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ledger", type=Path, required=True)
    parser.add_argument("--source-returns", type=Path, required=True)
    parser.add_argument("--owner-matches", type=Path, required=True)
    parser.add_argument("--native-trace", type=Path, required=True)
    parser.add_argument("--check-native", action="store_true", help="Run in lake env to replay six physical pairs.")
    args = parser.parse_args()
    paths = (args.ledger, args.source_returns, args.owner_matches, args.native_trace)
    if len({p.resolve() for p in paths}) != 4:
        parser.error("Use distinct paths for the native input and all three outputs.")
    check_local_moments()
    results = []
    for case in CASES:
        block = measure(*case)
        results.extend(block)
        print(f"k={case[0]} rich cells={block[-1]['eligible_cells']} "
              f"common bank={block[-1]['bank_size']} first full prefix={block[-1]['first_full_prefix']}",
              flush=True)
    receipts = square_receipts(args.native_trace)
    matching = list(geometric_owner_pairs())
    select_across_windows(matching)
    if args.check_native:
        check_native_pairs()
    write(args.ledger, results)
    write(args.source_returns, receipts)
    write(args.owner_matches, matching)


if __name__ == "__main__":
    main()
