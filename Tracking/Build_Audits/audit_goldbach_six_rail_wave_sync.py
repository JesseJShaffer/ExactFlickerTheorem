"""Compare historical midpoint/Extremis trials on paired primorial FTDM addresses."""

import argparse
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import lru_cache
from math import isqrt, prod
from pathlib import Path
from runpy import run_path
import subprocess
from tempfile import TemporaryDirectory

import numpy as np

from audit_goldbach_half_root_family import BASE, STEP, audit_direction, odd_prime_oracle, write_csv
from audit_goldbach_primorial_bisection import PrimorialPartition
from audit_goldbach_primorial_continuation import species, trial_factors


WORKSPACE = Path(__file__).resolve().parents[3]
HISTORICAL = WORKSPACE / "PartialResearchData/Misc-Python-Library/mur_step24_orientation_audit_v1_0.py"
WIDTH = 2310
UNITS = (1, 5, 7, 11)
RADII = ((1, 5), (0,), (3,), (2, 4), (3,), (0,))
RAIL_PAIRS = (((1, 11), (5, 7)), ((1, 1), (7, 7)), ((5, 11),),
              ((1, 5), (7, 11)), ((1, 7),), ((5, 5), (11, 11)))


def reflect(width, target, lower):
    eq, er = divmod(target, width)
    lq, lr = divmod(lower, width)
    return (lq, lr), (eq-lq-int(lr > er), (er-lr) % width)


def rail(width, qr):
    q, r = qr
    assert width % 12 == 6
    return (6*(q % 2) + r) % 12


def pulse(width, qr, modulus):
    q, r = qr
    return ((width % modulus)*q + r) % modulus == 0


def band(width, qr, source, depth):
    return source*int(pulse(width, qr, source**(depth+1))) - int(pulse(width, qr, source**depth))


def core_type(factors):
    if not factors:
        return "Core_Unit"
    singles = sum(e == 1 for e in factors.values())
    if singles == len(factors):
        return "Core_Singleton" if singles == 1 else "Core_MultiPrime"
    return "Core_Mixed" if singles else "Core_PurePower"


class OrientationAudit:
    def __init__(self, maximum):
        self.flags = odd_prime_oracle(maximum)
        self.primes = [2] + (2*np.flatnonzero(self.flags) + 1).tolist()
        self.small = self.primes[:bisect_right(self.primes, isqrt(maximum))]
        self.head = self.small[:bisect_right(self.small, 97)]

    def prime(self, n):
        return n == 2 or (n % 2 == 1 and bool(self.flags[n//2]))

    @lru_cache(maxsize=131072)
    def head_safe(self, q, r):
        n = WIDTH*q+r
        # First signed band is p-1 on a firing channel. Retain its prime self.
        safe = all(n < p*p or band(WIDTH, (q, r), p, 0) != p-1 for p in self.head)
        assert safe == all(n == p or n % p for p in self.head)
        return safe

    @lru_cache(maxsize=131072)
    def full_prime(self, q, r):
        n = WIDTH*q+r
        return n >= 2 and all(not pulse(WIDTH, (q, r), p)
                              for p in self.small[:bisect_right(self.small, isqrt(n))])

    def scan(self, target, stop, midpoint_first):
        indices = range(stop-1, 0, -1) if midpoint_first else range(1, stop)
        head_rank, winning_rank, witness = None, None, None
        for rank, i in enumerate(indices, start=1):
            a = self.primes[i]
            lower, upper = reflect(WIDTH, target, a)
            u = WIDTH*upper[0]+upper[1]
            assert u == target-a and rail(WIDTH, lower) == a % 12 and rail(WIDTH, upper) == u % 12
            if head_rank is None and rank <= 128 and self.head_safe(*upper):
                head_rank = rank
            if winning_rank is None and self.prime(u):
                assert self.full_prime(*lower) and self.full_prime(*upper)
                if a >= 7:
                    assert tuple(sorted((rail(WIDTH, lower), rail(WIDTH, upper)))) in RAIL_PAIRS[target % 12 // 2]
                    assert (target // 2-a) % 6 in RADII[target % 12 // 2]
                winning_rank, witness = rank, a
            if winning_rank is not None and (head_rank is not None or rank >= 128):
                break
        if winning_rank is None:
            raise ValueError(f"No prime pair on the complete prime-source carrier at {target}")
        return head_rank or 129, winning_rank, witness

    def target_row(self, target, selection):
        m = target//2
        stop = bisect_right(self.primes, m)
        ext_head, ext_rank, ext_a = self.scan(target, stop, False)
        mid_head, mid_rank, mid_a = self.scan(target, stop, True)
        delta = mid_head-ext_head
        prediction = "extremis" if delta > 1 else "midpoint" if delta < -1 else "balanced"
        faster = "extremis" if ext_rank < mid_rank else "midpoint" if mid_rank < ext_rank else "tie"
        diagonal = int(self.prime(m))
        seed = int(self.prime(target-3))
        q_missing = next(p for p in self.small if p > 2 and target % p)
        top_prime = self.primes[bisect_right(self.primes, target-3)-1]
        shield = int(top_prime > m and target-top_prime < q_missing*q_missing)
        assert shield == int(ext_a < m and ext_a < q_missing*q_missing)
        v2 = (target & -target).bit_length()-1
        odd_core = target >> v2
        kind = core_type(trial_factors(odd_core))
        assert diagonal == int(target % 12 in (2, 10) and kind == "Core_Singleton")
        assert (not seed or target % 3 != 0) and (not diagonal or mid_a == m)
        return {
            "selection": selection, "E": target, "rail": target % 12, "M": m, "M_mod6": m % 6,
            "M_quot_W": m//WIDTH, "M_slot_W": m%WIDTH, "M_phase_2W": m%(2*WIDTH),
            "v2": v2, "odd_core": odd_core, "core5": kind, "q_missing": q_missing,
            "diagonal": diagonal, "seed3": seed, "residual": int(not (diagonal or seed)),
            "shield": shield, "ext_head_rank": ext_head, "mid_head_rank": mid_head,
            "prediction": prediction, "ext_rank": ext_rank, "mid_rank": mid_rank, "faster": faster,
            "policy_rank": ext_rank if prediction == "extremis" else mid_rank,
            "ext_a": ext_a, "mid_a": mid_a,
        }


def check_old(rows):
    classes = Counter(r["prediction"] for r in rows)
    actual = Counter(r["faster"] for r in rows)
    assert classes == {"extremis": 3167, "midpoint": 3250, "balanced": 3583}
    assert actual == {"extremis": 4238, "midpoint": 5013, "tie": 749}
    assert [sum(r[key] for r in rows) for key in ("mid_rank", "ext_rank", "policy_rank")] == [70567, 74720, 54301]
    non_ties = [r for r in rows if r["faster"] != "tie"]
    strong = [r for r in non_ties if r["prediction"] != "balanced"]
    correct = sum((r["prediction"] if r["prediction"] != "balanced" else "midpoint") == r["faster"] for r in non_ties)
    assert (len(non_ties), correct) == (9251, 6766)
    assert (len(strong), sum(r["prediction"] == r["faster"] for r in strong)) == (6241, 5060)
    print("Historical replay", len(rows), "targets", dict(classes), dict(actual), flush=True)


def prefix17():
    w = 510510
    sources = (5, 7, 11, 13, 17)
    slots = np.arange(1, w, 6, dtype=np.int64)
    for t in (0, 1, 32):
        target, m = BASE+STEP*t, (BASE+STEP*t)//2
        eq, er = divmod(target, w)
        upper_slots = (er-slots) % w
        borrow = (slots > er).astype(np.int64)
        counts = []
        # Each source divides W. Compute the signed bands once per slot, then apply
        # the moving square onset and reflection in every physical block.
        bands = [(p, p*((slots % p) == 0)-1, p*((upper_slots % p) == 0)-1) for p in sources]
        for j in range((m-1)//w+1):
            low = w*j+slots
            high = w*(eq-j-borrow)+upper_slots
            assert np.array_equal(high, target-low)
            clear = (low >= 5) & (low < m)
            for p, lb, ub in bands:
                clear &= ((low < p*p) | (lb != p-1)) & ((high < p*p) | (ub != p-1))
            counts.append(int(np.count_nonzero(clear)))
        assert sum(counts) == 158+824175*t
        if t:
            assert counts[:-1] == [22275]*(37*t) and counts[-1] == 158
        print("Placed head-17 bands", t, len(counts), sum(counts), flush=True)


def phase_controls():
    for w in (6, 30, 210, WIDTH, 30030, 510510):
        for x in range(2*w, 2*w+120):
            assert rail(w, divmod(x+w, w)) == (x+6) % 12
            assert rail(w, divmod(x+2*w, w)) == x % 12
    for target in range(14, 600, 2):
        m = target//2
        for r in range(m-6):
            lo, hi = m-r, m+r
            admissible = lo % 12 in UNITS and hi % 12 in UNITS
            assert admissible == (r % 6 in RADII[target % 12 // 2])
            if admissible:
                assert tuple(sorted((lo % 12, hi % 12))) in RAIL_PAIRS[target % 12 // 2]
    for x, expected in ((25, 1), (85, 0)):
        assert int(pulse(30, divmod(x, 30), 25)) == expected
    assert band(30, divmod(49, 30), 7, 0) == 6 and band(30, divmod(109, 30), 7, 0) == -1


def native_pairs(project):
    # Include prime selves, squares, mixed powers, both borrow branches, and each target rail.
    cases = [(30, 240, a) for a in (5, 25, 49, 79, 85, 109)]
    cases += [(30, e, a) for e, a in ((4, 2), (6, 3), (8, 3), (10, 5), (12, 3), (12, 5))]
    cases += [(WIDTH, 2*(WIDTH+k), a) for k in range(6) for a in (3, 5, 49, WIDTH-1, WIDTH+k)]
    options = ", ".join(f"({w}, {e}, {a})" for w, e, a in cases)
    code = """import Goldbach.Research.FlickerFTDMTransmission
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
def emit (w e a : Nat) : IO Unit := do
  let pair := pairedRead w e (readTDMBurauState w a)
  for s in [pair.1, pair.2] do
    let frame := transmit w s.waveQuot s.waveSlot
    let fields := [s.n,s.waveQuot,s.waveSlot,s.lpfDivisor,s.lpfCofactor,s.gpfDivisor,s.gpfCofactor,
      s.bigOmega,s.smallOmega,s.oscSample.freqR,s.oscSample.amplitudeSq,s.oscSample.phaseCb]
    let bands := ([5,7,13] : List Nat).flatMap (fun p => ([0,1] : List Nat).map (frame.bandAt w p))
    IO.println <| String.intercalate "," (fields.map toString ++
      [reprStr s.species14, reprStr s.pseudo9] ++ bands.map toString)
"""
    code += "#eval show IO Unit from do\n  for (w,e,a) in ([" + options + "] : List (Nat × Nat × Nat)) do emit w e a\n"
    with TemporaryDirectory() as scratch:
        path = Path(scratch) / "SixRailRead.lean"
        path.write_text(code)
        run = subprocess.run(["lake", "--no-cache", "env", "lean", "-DwarningAsError=true", str(path)],
                             cwd=project, capture_output=True, text=True)
        if run.returncode:
            raise RuntimeError(run.stdout + run.stderr)
    observations = run.stdout.splitlines()
    assert len(observations) == 2*len(cases)
    rows = []
    for i, (w, e, a) in enumerate(cases):
        for side, (role, n, qr) in enumerate(zip(("lower", "upper"), (a, e-a), reflect(w, e, a))):
            fields = observations[2*i+side].split(",")
            factors = trial_factors(n)
            l, g = min(factors), max(factors)
            r = prod(p for p, d in factors.items() if d == 1)
            c = prod(p for p, d in factors.items() if d >= 3 and d % 2)
            s2 = n//(r*c**3)
            assert list(map(int, fields[:12])) == [n,*qr,l,n//l,g,n//g,sum(factors.values()),len(factors),r,s2,c**3]
            exact, pseudo = species(factors)
            assert [s.rsplit(".", 1)[-1] for s in fields[12:14]] == [exact, pseudo]
            signed = [band(w, qr, p, k) for p in (5, 7, 13) for k in (0, 1)]
            assert list(map(int, fields[14:])) == signed
            rows.append(dict(W=w,E=e,a=a,role=role,n=n,wave_quot=qr[0],wave_slot=qr[1],rail=rail(w,qr),
                             lpf=l,lpf_cofactor=n//l,gpf=g,gpf_cofactor=n//g,R=r,S_squared=s2,C_cubed=c**3,
                             species14=exact,pseudo9=pseudo,bands_5_7_13=" ".join(map(str,signed))))
    return rows


def legacy_core_controls(audit):
    # The three continuous bands contain no pure dyadic targets. Test these separately.
    for d in range(16, 24):
        row = audit.target_row(2**d, "dyadic_control")
        assert row["core5"] == "Core_Unit" and row["rail"] == (8 if d % 2 else 4)
    target = 740648
    assert all(not audit.prime(target-i) and not audit.prime(target//2-i)
               and not audit.prime(target//2+i) for i in range(36))
    assert audit.prime(67) and audit.prime(target-67) and core_type(trial_factors(target//8)) == "Core_Singleton"
    # Retain the archive's prime-indexed hypothesis. The six dyadic/chiral tags have two mod-12 images.
    upper = [p for p in audit.primes if p % 151200 == 1 and p > 11159]
    checked = 0
    for p in upper:
        for d in (89, 1709, 179, 1259, 359, 11159):
            e = p+d
            odd_core = e // (e & -e)
            assert core_type(trial_factors(odd_core)) == "Core_Mixed"
            assert e % 12 == (6 if d in (89, 1709) else 0)
            lo, hi = reflect(WIDTH, e, d)
            assert WIDTH*hi[0]+hi[1] == p and audit.full_prime(*lo) and audit.full_prime(*hi)
            checked += 1
    assert checked > 0
    print("Dyadic controls 8, interior fixture 740648, Step 165 distinct upper primes and pairs:",
          len(upper), checked, flush=True)


def interior_handoffs(rows, audit):
    selected = {}
    for row in rows:
        if row["residual"] and not row["shield"]:
            selected.setdefault((row["selection"], row["rail"]), row)
    assert len(selected) == 18
    ledger = []
    for row in selected.values():
        e = row["E"]
        h = e-5
        b = isqrt(h)//2
        cut = WIDTH*(h//(4*WIDTH))
        assert 5 < cut < (b+1)**2
        small = audit.primes[:bisect_right(audit.primes, h//(b+1))]
        classes = {c: np.array([p for p in small if p%6 == c], dtype=np.int64) for c in (1, 5)}
        for delta in {0: (2, -2), 1: (2,), 2: (-2,)}[e % 3]:
            partition = PrimorialPartition(e, 11)
            assert partition.width == WIDTH
            audit_direction(e, delta, small, classes, audit.flags, partition)
            child = [r for r in partition.rows({}) if r["a_hi_exclusive"] <= cut]
            assert child and child[-1]["a_hi_exclusive"] == cut
            def total(key):
                return sum(r[key] for r in child)
            assert total("lower_products") == total("lower_hits") == 0
            products = squares = 0
            for q in small[bisect_right(small,b):bisect_right(small,isqrt(h))]:
                cofs = classes[(3+delta)*q%6]
                first, last = max(q, (e-cut)//q+1), h//q
                products += max(0, bisect_right(cofs,last)-bisect_left(cofs,first))
                squares += int(first <= q <= last and (q*q-3-delta)%6 == 0)
            assert products == total("upper_products") and total("placed_floor") == total("pairs")
            assert delta != 2 or squares == 0
            ledger.append(dict(selection=row["selection"], E=e, rail=e%12, core5=row["core5"],
                               delta=delta,W=WIDTH,cut=cut,head=b,stage_supply=total("stage_supply"),
                               supply=total("supply"),upper_products=products,upper_squares=squares,
                               raw_floor=total("raw_floor"),upper_placed=total("upper_hits"),pairs=total("pairs")))
    return ledger


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ledger", required=True, type=Path)
    parser.add_argument("--interior-ledger", type=Path)
    parser.add_argument("--lean-project", type=Path)
    parser.add_argument("--native-traces", type=Path)
    args = parser.parse_args()
    outputs = [p.resolve() for p in (args.ledger, args.interior_ledger, args.native_traces) if p]
    if bool(args.native_traces) != bool(args.lean_project) or len(outputs) != len(set(outputs)):
        parser.error("Supply distinct outputs and specify the Lean project and native traces together.")
    historical = run_path(str(HISTORICAL))["residue_stratified_targets"](10000, 100000, 10000000, 5040, 20261005)
    aligned = [(2*m, f"block_{h}") for h in (32, 256, 1024) for m in range(h*WIDTH, (h+2)*WIDTH)]
    audit = OrientationAudit(max(max(historical), max(e for e, _ in aligned)))
    phase_controls()
    legacy_core_controls(audit)
    prefix17()
    old_rows = [audit.target_row(e, "october") for e in historical]
    check_old(old_rows)
    rows = [audit.target_row(e, selection) for e, selection in aligned]
    assert Counter(r["rail"] for r in rows) == {rail: 2310 for rail in range(0, 12, 2)}
    interior = interior_handoffs(rows, audit)
    if args.lean_project:
        traces = native_pairs(args.lean_project)
        write_csv(args.native_traces, traces)
        print("Native FTDM endpoint records", len(traces), flush=True)
    write_csv(args.ledger, rows)
    if args.interior_ledger:
        write_csv(args.interior_ledger, interior)
    print("Interior signed rays and minimum raw floor", len(interior), min(r["raw_floor"] for r in interior), flush=True)
    print("Aligned targets", len(rows), "residual", sum(r["residual"] for r in rows), flush=True)


if __name__ == "__main__":
    main()
