"""Measure disjoint semiprime areas and reflect their factors at the same physical target."""

import argparse
import csv
import subprocess
from collections import Counter, defaultdict
from math import gcd, isqrt, prod
from pathlib import Path
from tempfile import TemporaryDirectory

import gmpy2
import numpy as np

from audit_goldbach_offset_cofactors import primes_through
from audit_goldbach_primorial_continuation import species, trial_factors
from audit_goldbach_rail_cells import upper_owners


WHEEL = 30030
BAND = (399*WHEEL, 420*WHEEL)


def ceil_root(n, k):
    root, exact = gmpy2.iroot(n, k)
    return int(root) + int(not exact)


def factorization(n, owners):
    factors = Counter()
    while n > 1:
        p = int(owners[n//2]) or n
        factors[p] += 1
        n //= p
    return factors


def weighted_exchange(e, z, inputs, owners, supply):
    """Check the rowwise majorization used with the analytic weighted sieve."""
    y = ceil_root(e, 3)
    weight = units = squares = high_triples = low_triples = 0
    for a in map(int, inputs):
        g = e-a
        fs = factorization(g, owners)
        if not fs:
            units += 1
        if any(p < z for p in fs):
            continue
        k = sum(p < y for p in fs)
        weight += 2-k
        if any(v > 1 for v in fs.values()):
            squares += 1
        elif len(fs) >= 3 and k < 2:
            assert len(fs) == 3 and k == 1
            if a >= y:
                high_triples += 1
            else:
                low_triples += 1
    reduced = weight-2*units-2*squares-high_triples-low_triples
    assert reduced <= 2*supply
    return reduced


def square_floors(e, w, xs, primes, owners):
    """Upper-bound the union using individual proper pulse rays and partial overlap credit."""
    addresses = np.array(sorted(xs), dtype=np.int64)
    gaps = e-addresses
    blocked = np.zeros(len(xs), dtype=bool)
    tail = np.zeros(len(xs), dtype=np.int32)
    early = np.zeros_like(tail)
    first = np.zeros_like(tail)
    for p in primes[:np.searchsorted(primes, isqrt(e), side="right")]:
        ray = (gaps >= p*p) & (gaps%p == 0)
        if w%p == 0:
            blocked |= ray
        else:
            first[ray & (first == 0)] = p
            tail += ray
            if p**4 <= e:
                early += ray
    eligible = ~blocked
    raw = int(np.count_nonzero(eligible)-sum(tail[eligible]))
    # Deduplicate just the sources through the fourth root without inspecting larger intersections.
    credit = int(np.maximum(early[eligible]-1, 0).sum())
    exact = int(np.count_nonzero(eligible & (tail == 0)))
    assert raw <= raw+credit <= exact
    assert exact == np.count_nonzero(owners[gaps//2] == 0)
    # Once the head reaches a row's first source, all its later repeated strikes
    # leave the tail budget. A row with a single strike carries zero credit.
    repeated = eligible & (tail > 1)
    increments = Counter()
    for p, n in zip(first[repeated], tail[repeated]):
        increments[int(p)] += int(n)-1
    head = {30030: 13, 2310: 11}[w]
    first_positive = head if raw > 0 else ""
    running = raw
    for p in sorted(increments):
        assert head < p and p**3 <= e
        running += increments[p]
        if first_positive == "" and running > 0:
            first_positive = p
    assert running == exact
    exact_head = max(increments, default=head)
    return raw, raw+credit, first_positive, exact_head


def next_stage(e, w, edges):
    p = {30030: 17, 2310: 13}[w]
    whole = (1 << p)-1
    inverse = pow(w, -1, p)
    covered = direct = 0
    seed_phases = set()
    for a, q, r in edges:
        ends = (e-q, e-r)
        if gcd(a, w) != 1:
            continue
        live = tuple(gcd(n, w) == 1 for n in ends)
        if not any(live):
            continue
        roots = tuple(-n*inverse % p for n in (a,*ends))
        choices = [whole ^ (1 << root) if available else 0 for root, available in zip(roots[1:],live)]
        survives = (whole ^ (1 << roots[0])) & (choices[0] | choices[1])
        if all(live):
            losses = 1 + int((r-q)%p == 0 and q*(r-1)%p != 0)
            assert p-survives.bit_count() == losses
            if (r-q)%p:
                seed_phases.add(roots[0])
        covered |= survives
        # Independently check physical values on every child still needed by the union.
        for j in range(p):
            if (direct >> j) & 1:
                continue
            shift = j*w
            if gcd(a+shift, w*p) == 1 and any(gcd(n+shift,w*p) == 1 for n in ends):
                direct |= 1 << j
    assert direct == covered
    assert len(seed_phases) < 2 or covered == whole
    return p, covered.bit_count(), len(seed_phases)


def measure(e, name, lo, hi, w, owners, primes):
    z = ceil_root(e, 8)
    inputs = primes[np.searchsorted(primes, lo):np.searchsorted(primes, hi)]
    inputs = inputs[(inputs > 2) & (e % inputs != 0)]
    gaps = e-inputs
    least = owners[gaps//2]
    supply_prime = int(np.count_nonzero((least == 0) & (gaps >= z)))
    proper = least >= z
    lower, q = inputs[proper], least[proper]
    r = (e-lower)//q
    mask = (q < r) & (owners[r//2] == 0)
    edges = [(int(a), int(b), int(c)) for a, b, c in zip(lower[mask], q[mask], r[mask])]
    degree = Counter(v for edge in edges for v in edge)
    degree_limit = 1+int(np.searchsorted(primes, e//z, side="right"))
    assert max(degree.values(), default=0) <= degree_limit
    all_inputs = {x for _, q, r in edges for x in (q, r)}
    all_winners = sum(not owners[(e-x)//2] for x in all_inputs)
    used = set()
    selected = []
    for edge in edges:
        a, b, c = edge
        assert a+b*c == e and len(set(edge)) == 3 and gcd(a, b*c) == 1
        if used.isdisjoint(edge):
            used.update(edge)
            selected.append(edge)
    assert len(used) == 3*len(selected) and all(used.intersection(edge) for edge in edges)
    assert len(edges) <= sum(degree[p] for p in used) <= len(used)*degree_limit
    groups = Counter()
    by_owner = defaultdict(list)
    winners = head_survivors = seed_three = checked_rails = 0
    first = None
    for a, b, c in selected:
        flags = []
        for x in (b, c):
            g = e-x
            # Receive the original complement at the new address, with its actual borrow.
            ej, er = divmod(e, w)
            xj, xr = divmod(x, w)
            assert divmod(g, w) == (ej-xj-int(er < xr), (er-xr) % w)
            owner = int(owners[g//2])
            if owner:
                assert owner*owner <= g and e % owner and owner != x
                by_owner[owner].append(x)
            else:
                winners += 1
            if gcd(g, w) == 1 or (not owner and w % g == 0):
                head_survivors += 1
            flags.append(g % 3 != 0)
        if min(a, b) <= 3:
            seed_three += 1
            continue
        clears = sum(flags)
        groups[clears] += 1
        expected = {0: 2, 6: 2, 4: 1, 10: 1, 2: 2*int(b%3 == 1), 8: 2*int(b%3 == 1)}
        assert clears == expected[e%12]
        checked_rails += 1
        if first is None and any(owners[(e-x)//2] == 0 for x in (b,c)):
            first = (w, e, a, b, c)
    for p, xs in by_owner.items():
        assert all(x%p == e%p for x in xs)
        assert len(xs) <= (max(xs)-min(xs))//p+1
    transfers = 2*len(selected)
    assert transfers == winners+sum(map(len, by_owner.values()))
    assert winners <= head_survivors and seed_three+checked_rails == len(selected)
    xs = {v for _, b, c in selected for v in (b,c)}
    raw, credited, positive, exact_head = square_floors(e,w,xs,primes,owners)
    all_raw, all_credited, all_positive, all_exact_head = square_floors(e,w,all_inputs,primes,owners)
    next_p, live_children, isolated_seeds = next_stage(e, w, edges)
    if first:
        for x in first[2:]:
            assert trial_factors(x) == {x: 1}
            assert trial_factors(e-x) == factorization(e-x, owners)
    exchange = weighted_exchange(e, z, inputs, owners, supply_prime+len(edges)) if name == "whole" else ""
    return dict(E=e, rail=e%12, window=name, W=w, lo=lo, hi=hi, Z=z, prime_inputs=len(inputs),
                rough_prime_partners=supply_prime, proper_rows=len(edges), max_label_degree=max(degree.values(), default=0),
                degree_ceiling=degree_limit, all_factor_inputs=len(all_inputs), all_transfer_winners=all_winners,
                selected=len(selected), factor_inputs=transfers, small_seed_rows=seed_three,
                clear3_neither=groups[0], clear3_one=groups[1], clear3_both=groups[2],
                prefix_clear=head_survivors, transfer_winners=winners, differing_LPFs=len(by_owner),
                largest_LPF_fiber=max(map(len, by_owner.values()), default=0),
                raw_floor=raw, fourth_root_credit_floor=credited, all_raw_floor=all_raw,
                all_fourth_root_credit_floor=all_credited,
                first_positive_head=positive, exact_head=exact_head, all_first_positive_head=all_positive,
                all_exact_head=all_exact_head,
                incoming_p=next_p, live_children=live_children, distinct_single_loss_phases=isolated_seeds,
                twice_adjusted_weight=exchange, both_halves_inputs="", both_halves_winners=""), first, all_inputs


def band_counts(owners, primes):
    lo, hi = BAND
    xs = primes[(primes >= 11) & (primes <= 907)]
    bs = xs[xs <= 67]
    pending = np.arange(lo, hi, 2)
    certificate = np.zeros((len(pending), 2), dtype=np.int32)
    for x in xs:
        candidates = pending[owners[(pending-x)//2] == 0]
        for b in bs:
            if b == x:
                continue
            ok = owners[(candidates-x*b)//2] == 0
            certificate[(candidates[ok]-lo)//2] = (x,b)
            candidates = candidates[~ok]
        pending = pending[certificate[(pending-lo)//2, 0] == 0]
        if not len(pending):
            break
    assert not len(pending)
    targets = np.arange(lo, hi, 2)
    x, b = certificate.T
    a = targets-x*b
    assert np.all((a > x*b) & (b != x))
    assert not np.any(owners[a//2]) and not np.any(owners[(targets-x)//2])
    for base, limit in ((402*WHEEL, 22), (413858*30, 58)):
        at = (base<=targets) & (targets<base+60)
        assert at.sum() == 30 and min(x[at]) > limit
        first = int(np.searchsorted(primes, base-limit))
        assert primes[first] > base+56
    rows = []
    for rail in range(0,12,2):
        at = targets % 12 == rail
        hardest = np.flatnonzero(at & (x == max(x[at])))[0]
        rows.append(dict(rail=rail, targets=int(at.sum()), above_old_prefix=int(np.count_nonzero(at & (targets>=12000000))),
                         largest_first_factor=int(x[hardest]), E=int(targets[hardest]), input_a=int(a[hardest]),
                         transferred=int(x[hardest]), other_factor=int(b[hardest]),
                         upper_prime=int(targets[hardest]-x[hardest])))
    return rows


def clock_steps(witnesses):
    stages = ((2,3), (6,5), (30,7), (210,11), (2310,13), (30030,17))
    records = {}
    for _, e, a, q, r in witnesses:
        for w, p in stages:
            addrs = (a,e-q,e-r)
            roots = tuple(-n*pow(w,-1,p)%p for n in addrs)
            assert (roots[0]==roots[1]) == (q*(r-1)%p == 0)
            assert (roots[0]==roots[2]) == (r*(q-1)%p == 0)
            assert (roots[1]==roots[2]) == ((r-q)%p == 0)
            clear = 0
            for j in range(p):
                actual = tuple((n+w*j)%p != 0 for n in addrs)
                assert actual == tuple(j!=v for v in roots)
                clear += all(actual)
            assert clear == p-len(set(roots)) and clear >= p-3
            records[w,p,e,a,q,r] = roots
    return records


def native_receipts(witnesses, clocks):
    cases = [(w,e,x) for w,e,a,q,r in witnesses for x in (a,q,r)]
    data = ", ".join(f"({w},{e},{x})" for w,e,x in cases)
    program = """import Goldbach.Research.FlickerFTDMTransmission
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
#eval show IO Unit from do
  let cases : List (Nat × Nat × Nat) := [CASES]
  for (w,e,x) in cases do
    let hit := pairedRead w e (readTDMBurauState w x)
    for s in [hit.1,hit.2] do
      let fields := [w,e,x,s.n,s.waveQuot,s.waveSlot,s.lpfDivisor,s.lpfCofactor,s.gpfDivisor,
        s.gpfCofactor,s.oscSample.freqR,s.oscSample.amplitudeSq,s.oscSample.phaseCb]
      IO.println <| String.intercalate "," (fields.map toString ++ [reprStr s.species14,reprStr s.pseudo9])
  let clocks : List (Nat × Nat × Nat × Nat × Nat × Nat) := [CLOCKS]
  for (w,p,e,a,q,r) in clocks do
    for n in [a,e-q,e-r] do
      let phase := uniqueStruckCopyIndex w p n
      let bands := (List.range p).map fun j => flickerBand w j n p 0
      IO.println <| String.intercalate "," (["clock"] ++ [w,p,e,a,q,r,n,phase].map toString ++ bands.map toString)
""".replace("CASES", data).replace("CLOCKS", ", ".join(str(k) for k in clocks))
    with TemporaryDirectory() as work:
        path = Path(work)/"FactorTransfers.lean"
        path.write_text(program)
        run = subprocess.run(["lean", "-DwarningAsError=true", str(path)], text=True, capture_output=True, check=True)
    pending = Counter((w,e,x,n) for w,e,x in cases for n in (x,e-x))
    stages = {(w,p,e,a,q,r,n): phase for (w,p,e,a,q,r), roots in clocks.items()
              for n, phase in zip((a,e-q,e-r),roots)}
    for line in run.stdout.splitlines():
        fields = line.split(",")
        if fields[0] == "clock":
            key = tuple(map(int, fields[1:8]))
            p = key[1]
            phase = stages.pop(key)
            assert int(fields[8]) == phase
            assert list(map(int, fields[9:])) == [p-1 if j==phase else -1 for j in range(p)]
            continue
        w,e,x,n = map(int,fields[:4])
        assert pending[w,e,x,n] > 0
        pending[w,e,x,n] -= 1
        fs = trial_factors(n)
        l, g = min(fs), max(fs)
        R = prod(p for p,v in fs.items() if v == 1)
        C = prod(p**3 for p,v in fs.items() if v >= 3 and v%2)
        assert list(map(int,fields[4:13])) == [*divmod(n,w),l,n//l,g,n//g,R,n//(R*C),C]
        assert tuple(f.rsplit(".",1)[-1] for f in fields[13:]) == species(fs)
    assert not any(pending.values()) and not stages
    print(f"{2*len(cases)} native received endpoints and {3*sum(key[1] for key in clocks)} native signed bands")


def write_csv(path, records):
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=records[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--windows", type=Path, required=True)
    parser.add_argument("--band", type=Path, required=True)
    parser.add_argument("--native", action="store_true", help="Replay prime, semiprime and transferred endpoints with Lean.")
    args = parser.parse_args()
    if args.windows.resolve() == args.band.resolve():
        parser.error("Choose two distinct output paths.")
    anchors = (2*WHEEL, 4*WHEEL, 400*WHEEL, 16358*2310)
    ceiling = max(*anchors, BAND[1])+60
    owners = upper_owners(0, ceiling, primes_through(isqrt(ceiling)))
    primes = 1+2*np.flatnonzero(owners == 0)
    primes[0] = 2  # The address 1 has no square strike. Include the prime seed 2 in pi.
    windows = []
    witnesses = []
    for anchor in anchors:
        for c in range(0,60,2):
            e = anchor+c
            w = 2310 if anchor > BAND[1] else WHEEL
            if anchor <= 4*WHEEL:
                record, proof, _ = measure(e,"whole",3,e,w,owners,primes)
                windows.append(record)
                if anchor == 2*WHEEL and c < 12:
                    assert proof is not None
                    witnesses.append(proof)
            else:
                cut = (e//2//w)*w
                halves = []
                for label, lo, hi in (("left",cut-w,cut),("right",cut,cut+w),("union",cut-w,cut+w)):
                    record, _, xs = measure(e,label,lo,hi,w,owners,primes)
                    if label == "union":
                        assert xs == halves[0] | halves[1]
                        common = halves[0] & halves[1]
                        record["both_halves_inputs"] = len(common)
                        record["both_halves_winners"] = sum(not owners[(e-x)//2] for x in common)
                    else:
                        halves.append(xs)
                    windows.append(record)
    band = band_counts(owners, primes)
    clocks = clock_steps(witnesses)
    if args.native:
        native_receipts(witnesses, clocks)
    write_csv(args.windows, windows)
    write_csv(args.band, band)
    print(f"{len(windows)} windows, {sum(r['targets'] for r in band)} band targets")


if __name__ == "__main__":
    main()
