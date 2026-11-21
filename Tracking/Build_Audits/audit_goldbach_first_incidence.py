"""Replay v07 and test fixed-target certificates using exact rational and integer counts."""

from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import Counter
import csv
from fractions import Fraction
from heapq import heapify, heapreplace
from importlib.util import module_from_spec, spec_from_file_location
from math import gcd, isqrt, prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from audit_goldbach_offset_cofactors import primes_through


DATA = Path(__file__).resolve().parents[2] / "research" / "rank2_spatial_gap_bound"


def cube_root(x):
    return bisect_right(range(x + 1), x, key=lambda k: k**3) - 1


def segmented_primes(lo, hi, primes):
    """Independent endpoint oracle for the replay windows, which all start above 2."""
    assert lo >= 2
    flags = bytearray(b"\x01") * (hi - lo + 1)
    for q in primes[:bisect_right(primes, isqrt(hi))]:
        first = max(q*q, ((lo + q - 1) // q) * q)
        if first <= hi:
            flags[first-lo::q] = bytes((hi - first) // q + 1)
    return {lo + i for i, flag in enumerate(flags) if flag}


def large_products(lo, hi, z, primes):
    """Place each residual product from its LPF and the exact clipped GPF interval."""
    assert hi < (z+1)**3 and primes[-1] >= hi // (z+1)
    owners = {}
    for q in primes[bisect_right(primes, z):bisect_right(primes, isqrt(hi))]:
        first = max(q, (lo+q-1)//q)
        for t in primes[bisect_left(primes, first):bisect_right(primes, hi//q)]:
            assert q*t not in owners
            owners[q*t] = q
    return owners


def energy_threshold(n, channels, hits, credit=0):
    """Keep means n/q fixed and optimize over integer totals of at least n+credit."""
    means = {q: Fraction(n, q) for q in channels}
    counts = Counter()
    heap = [(1 - 2*m, q) for q, m in means.items()]
    heapify(heap)
    for _ in range(n+credit):
        slope, q = heap[0]
        counts[q] += 1
        heapreplace(heap, (slope + 2, q))
    # At these fixtures the optimum for totals >= n occurs at n.
    assert n > 0 and slope >= 0
    assert all(2*k - 1 <= 2*means[q] + slope <= 2*k + 1
               for q in channels for k in [counts[q]])
    energy = sum((hits[q]-m)**2 for q, m in means.items())
    floor = sum((counts[q]-m)**2 for q, m in means.items())
    if energy < floor:
        assert sum(hits.values()) < n+credit
    return energy/n, floor/n


def phase_cap(slots, q, target=None):
    """Largest hit count over origin shifts, with two classes separated by E mod q."""
    bins = [0] * q
    for a in slots:
        bins[a % q] += 1
    if target is None or target % q == 0:
        return max(bins)
    return max(count + bins[(r+target) % q] for r, count in enumerate(bins))


def paired_prefix_floor(slots, channels, target):
    def budget(k):
        locked = prod(channels[:k])
        remain = [a for a in slots if gcd(a, locked) == gcd(target-a, locked) == 1]
        tail = sum(phase_cap(remain, q, target) for q in channels[k:])
        return len(remain) - tail, len(remain), tail

    # Locking a channel removes at most its previous cap and shrinks every later cap.
    k = bisect_left(range(len(channels)+1), True, key=lambda k: budget(k)[0] > 0)
    margin, size, tail_cap = budget(k)
    assert k <= len(channels) and margin > 0 and (k == 0 or budget(k-1)[0] <= 0)
    return k, size, tail_cap


def check_window(row, primes):
    full = row["regime"] == "LEGENDRE_SQ_SHELL"
    x = int(row["scale_X"])
    s = isqrt(x)
    wheel = int(row["W_s"])
    lo = s*s + 1 if full else x | 1
    hi = (s+1)**2 - 1 if full else lo + 2*cube_root(lo) - 2
    lo |= 1
    hi -= 1 - hi % 2
    z = cube_root(hi)
    assert z == int(row["z3_cbrt"])
    small = [q for q in primes[:bisect_right(primes, z)] if wheel % q]
    wheel_slots = [a for a in range(lo, hi+1, 2) if gcd(a, wheel) == 1]
    mid = prod(small)
    slots = [a for a in wheel_slots if gcd(a, mid) == 1]
    products = large_products(lo, hi, z, primes)
    hits = Counter(products[a] for a in slots if a in products)
    oracle = segmented_primes(lo, hi, primes)
    assert set(slots) - products.keys() == oracle
    channels = primes[bisect_right(primes, z):bisect_right(primes, isqrt(hi))]
    er, floor = energy_threshold(len(slots), channels, hits)
    assert (len(wheel_slots), len(slots), sum(hits.values()), max(hits.values()), len(oracle)) == tuple(
        int(row[f]) for f in ("rough_carrier", "actual_rz", "bp2_closures_Tz", "bp2_max_hq", "exact_primes_headroom"))
    assert round(float(er), 4) == float(row["true_e2_over_rz"])
    print(row["regime"], x, "rough", len(slots), "E2/N", round(float(er), 5),
          "cover floor/N", round(float(floor), 5), "certifies", er < floor)
    if not full:
        return
    blind = len(wheel_slots) - sum(phase_cap(wheel_slots, q) for q in small)
    if x == 100_000:
        phases = (1, 1, 13, 3, 2, 0, 18, 20, 31)
        assert small == [13, 17, 19, 23, 29, 31, 37, 41, 43]
        survivors = sum(all((a-lo) % q != c for q, c in zip(small, phases)) for a in wheel_slots)
        assert (blind, survivors, int(row["adv_burau_rz_surviving"])) == (68, 72, 73)
    print("  one-sided band 1 all-phase floor", blind)

    check_pairs(wheel_slots, lo, hi, 2*(s+1)**2, wheel, primes, x <= 1_000_000)


def check_pairs(wheel_slots, lo, hi, target, wheel, primes, check_energy=False):
    upper = target-lo
    z = cube_root(upper)
    products = large_products(lo, upper, z, primes)
    small = [q for q in primes[:bisect_right(primes, z)] if wheel % q]
    paired = [a for a in wheel_slots if gcd(target-a, wheel) == 1]
    cleaned = [a for a in paired if a not in products and target-a not in products]
    k, size, cap = paired_prefix_floor(cleaned, small, target)
    oracle = segmented_primes(lo, upper, primes)
    pair_count = sum(a in oracle and target-a in oracle for a in range(lo, hi+1, 2))
    assert 0 < size-cap <= pair_count
    print("  E", target, "after products", len(cleaned), "last locked", small[k-1] if k else 0,
          "unlocked channels", len(small)-k, "remaining", size, "tail cap", cap,
          "guaranteed", size-cap, "actual pairs", pair_count)

    if check_energy:
        mid = prod(small)
        slots = [a for a in paired if gcd(a, mid) == gcd(target-a, mid) == 1]
        channel_rows = {a: {products.get(a), products.get(target-a)} - {None} for a in slots}
        hits = Counter(q for owners in channel_rows.values() for q in owners)
        credits = [a for a, owners in channel_rows.items() if len(owners) == 2]
        assert pair_count + sum(hits.values()) == len(slots) + len(credits)
        channels = primes[bisect_right(primes, z):bisect_right(primes, isqrt(upper))]
        er, floor = energy_threshold(len(slots), channels, hits)
        print("  paired rough", len(slots), "hits", sum(hits.values()), "E2/N",
              round(float(er), 5), "cover floor/N", round(float(floor), 5), "certifies", er < floor)
        _, credited_floor = energy_threshold(len(slots), channels, hits, len(credits))
        print("  distinct-owner credits", len(credits), "credited floor/N", round(float(credited_floor), 5),
              "certifies", er < credited_floor)
        for a in credits:
            print("    collision", a, products[a], a//products[a], target-a, products[target-a],
                  (target-a)//products[target-a])


def check_lanes():
    spec = spec_from_file_location("gate1_replay", DATA / "08_gate1_w210_analytic_vs_hl_audit.py")
    gate1 = module_from_spec(spec)
    spec.loader.exec_module(gate1)
    for width in (2, 208, 210, 212, 420, 630):
        interior = {u: sum(gcd(u+i, 210) == 1 for i in range(1, width)) for u in gate1.U210}
        admissible = [count for u, count in interior.items() if gcd(u+width, 210) == 1]
        ah, full, low, high = gate1._w210_phase_hists(width)
        assert Counter(admissible) == dict(ah) and Counter(interior.values()) == dict(full)
        assert (min(admissible), max(admissible)) == (low, high)
    for f in ("v07_first_incidence_all_gaps.csv", "v08_gate1_w210_all_gaps.csv"):
        with (DATA / f).open() as source:
            rows = list(csv.DictReader(source))
        for row in rows:
            p, g = int(row["first_incidence_p1"]), int(row["gap_g"])
            lane_count = sum(gcd(p+i, 6) == 1 for i in range(1, g))
            assert 3*lane_count + (g % 6 or 3) == g
            if g == 210 and "w210_min_int" in row:
                print("stored W210 open count", row["w210_min_int"], "corrected",
                      gate1._w210_phase_hists(g)[2])
        print(f, len(rows), "mod-6 identities")


def check_lean_samples(project, primes):
    """Execute the actual clock predictor for all endpoints of the 60-row energy example."""
    target, wheel, lo, hi = 2_004_002, 30_030, 1_000_001, 1_002_000
    z = cube_root(target-lo)
    small = prod(primes[:bisect_right(primes, z)])
    slots = [a for a in range(lo, hi+1, 2) if gcd(a, small) == gcd(target-a, small) == 1]
    assert len(slots) == 60
    # Cover the unit, prime seeds, square, cube, overlapping powers and mixed species.
    ns = sorted({1, 2, 3, 5, 7, 49, 135, 185, 343, 539, 3**5 * 5**2, *slots,
                 *(target-a for a in slots)})
    code = """import Goldbach.Research.FlickerFTDMTransmission
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission
open ExactFlickerTheorem.Goldbach.Research.PairedFTDMWave
def emitSamples (ns : List Nat) : IO Unit := do
  for n in ns do
    let s := receive 30030 (transmit 30030 (n/30030) (n%30030))
    unless s == sampleFromPulses 30030 n do
      throw (IO.userError s!"receiver mismatch at {n}")
    let fields := [s.n, s.waveQuot, s.waveSlot, s.lpfDivisor, s.lpfCofactor,
      s.gpfDivisor, s.gpfCofactor, s.gpfShellPrecursor, s.oscSample.freqR,
      s.oscSample.amplitudeSq, s.oscSample.phaseCb, s.bigOmega, s.smallOmega,
      s.rsc5.k, s.rsc5.j, s.rsc5.j0, s.rsc5.ell, s.rsc5.c0, s.rsc5.s, s.rsc5.B,
      if s.species14 = .P_A then 1 else 0]
    IO.println (String.intercalate "," (fields.map toString))
"""
    with TemporaryDirectory() as scratch:
        fixture = Path(scratch) / "SampleReplay.lean"
        square_return = """
#eval show IO Unit from do
  let x := sampleFromPulses 30 49
  let y := sampleFromPulses 30 6349
  let fields := [x.waveQuot, x.waveSlot, x.lpfDivisor, x.lpfCofactor, x.gpfDivisor,
    y.waveQuot, y.waveSlot, y.lpfDivisor, y.lpfCofactor, y.gpfDivisor,
    if x.species14 = .SQ_A then 1 else 0, if y.species14 = .P_B then 1 else 0]
  IO.println (String.intercalate "," (fields.map toString))
"""
        fixture.write_text(code + "#eval emitSamples " + str(ns) + "\n" + square_return)
        result = run(["lake", "--no-cache", "env", "lean", str(fixture)],
                     cwd=project, check=True, text=True, capture_output=True)
    owners = {}
    output = result.stdout.splitlines()
    assert output[-1] == "1,19,7,7,7,211,19,7,907,907,1,1"
    for row, n in zip(output[:-1], ns, strict=True):
        obs = [int(t) for t in row.split(",")]
        # Independent division oracle with multiplicity, used only for verification.
        t, factors = n, Counter()
        for p in primes:
            if p*p > t:
                break
            while t % p == 0:
                t //= p
                factors[p] += 1
        if t > 1:
            factors[t] += 1
        q, g = min(factors, default=1), max(factors, default=1)
        r = s2 = c3 = 1
        k = j = ell = shared = b = 0
        for p, e in factors.items():
            cube = min(e % 2, e // 2)
            lin, sq = e % 2 - cube, e // 2 - cube
            r *= p**lin
            s2 *= p**(2*sq)
            c3 *= p**(3*cube)
            k += lin
            j += int(sq > 0)
            ell += cube
            shared += int(sq > 0) * cube
            b += sq
        assert obs == [n, n//wheel, n % wheel, q, n//q, g, n//g, n//g**factors[g], r,
                       s2, c3, factors.total(), len(factors), k, j, j-shared, ell, ell-shared,
                       shared, b, int(factors.total() == 1)], (n, obs)
        owners[n] = set() if obs[-1] else {obs[3]}
    sizes = [len(owners[a] | owners[target-a]) for a in slots]
    assert (sizes.count(0), sum(sizes), sizes.count(2)) == (27, 41, 8)
    print("Lean FTDM predictor", len(ns), "endpoint records,", len(slots),
          "paired rows, 27 prime pairs, 41 owner hits, 8 distinct-owner credits")
    print("Lean squarorial return on grid 30, slot 19: 49 = 7*7 (SQ_A) to 6349 = 7*907 (P_B)")

    # Exercise borrowed addresses, empty spectra, channel onset, the square edge,
    # a cofactor above the frame cutoff, and continued phase on a new primorial.
    checks = """
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator
#eval show IO Unit from do
  for A in [1, 6, 30] do
    for n in List.range 65 do
      let sample := receive A (transmit A (n/A) (n%A))
      unless sample == FTDMPulseLocalSet.decodeFTDMSample A n do
        throw (IO.userError s!"native mismatch at {A}, {n}")
  for n in [49, 259, 343] do
    let f := transmit 30 (n/30) (n%30)
    let s := receive 30 f
    let bands := (List.range 4).map (f.bandAt 30 7)
    unless (f.rows.lookup 7).getD [] == ((List.range (Nat.log 7 n + 1)).map (f.bandAt 30 7)) do
      throw (IO.userError s!"stored band mismatch at {n}")
    IO.println (String.intercalate "," (([n, f.peeledDivisor, n/f.peeledDivisor,
      s.lpfDivisor, s.lpfCofactor, s.gpfDivisor, s.gpfCofactor,
      s.oscSample.freqR, s.oscSample.amplitudeSq, s.oscSample.phaseCb] : List Nat).map toString
      ++ bands.map toString))
  let f := transmit 30 8 19
  unless f.rows.lookup 37 == none && (List.range 3).map (f.bandAt 30 37) == [36,-1,0] do
    throw (IO.userError "missing quotient-shear frequency")
  let (primes, squares) := timingTracks 30 {47,49,51,53,55} .PS_SQ
  unless BurauPseudoGapRepresentation.directedGapPairs primes squares == {(47,49)} &&
      BurauPseudoGapRepresentation.directedGapPairs squares primes == {(49,53)} do
    throw (IO.userError "directed prime and pseudo-square times disagree")
  for e in [4, 6, 10, 50, 98, 120, 128, 308] do
    IO.println (String.intercalate "," (((frameWinners 30 e).sort (· ≤ ·)).map toString))
"""
    with TemporaryDirectory() as scratch:
        fixture = Path(scratch) / "FrameReplay.lean"
        fixture.write_text(code + checks)
        result = run(["lake", "--no-cache", "env", "lean", str(fixture)],
                     cwd=project, check=True, text=True, capture_output=True)
    rows = [[int(x) for x in line.split(",")] for line in result.stdout.splitlines()]
    assert rows[:3] == [
        [49, 49, 1, 7, 7, 7, 7, 1, 49, 1, 6, 6, -1, 0],
        [259, 7, 37, 7, 37, 37, 7, 259, 1, 1, 6, -1, 0, 0],
        [343, 343, 1, 7, 49, 7, 49, 1, 1, 343, 6, 6, 6, -1],
    ]
    for e, received in zip([4, 6, 10, 50, 98, 120, 128, 308], rows[3:], strict=True):
        assert received == [a for a in range(2, e//2+1) if a in primes and e-a in primes], e
    print("Finite signed FTDM frames: 195 native code comparisons, 3 square/cube/quotient fixtures,"
          " directed prime/pseudo offsets 2 and 4, 8 complete paired readouts")



def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", type=Path, help="Run the native FTDM predictor in this built Lake project")
    args = parser.parse_args()
    check_lanes()
    with (DATA / "v07_three_band_burau_capacity.csv").open() as source:
        rows = list(csv.DictReader(source))
    max_scale = max(int(row["scale_X"]) for row in rows)
    top = (isqrt(max_scale)+2)**2 * 2
    primes = primes_through(top // cube_root(top) + 100)
    for row in rows:
        check_window(row, primes)
    for target in (4_181_168, 8_388_608):
        midpoint = target//2
        lo, hi = (midpoint-2*isqrt(midpoint)) | 1, (midpoint-1) | 1
        wheel = 30_030
        wheel_slots = [a for a in range(lo, hi+1, 2) if gcd(a, wheel) == 1]
        check_pairs(wheel_slots, lo, hi, target, wheel, primes)
    if args.lean_project:
        check_lean_samples(args.lean_project.resolve(), primes)


if __name__ == "__main__":
    main()
