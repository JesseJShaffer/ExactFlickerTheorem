"""Count all thirty physical coefficients in each 60-cell by carry-free integer multiplication."""

import argparse
import csv
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import gmpy2
import numpy as np

from audit_goldbach_offset_cofactors import primes_through
from audit_goldbach_primorial_continuation import species, trial_factors
from audit_goldbach_progression_moments import odd_prime_window


HEAD = 19
SHORT_WIDTH = 4096
SCALES = (60, 240, 960, 3840, 69900, 90000, 120000, 150000)


def upper_owners(lo, hi, sources):
    """Fill each odd address once, in increasing order of proper square-onset source."""
    owners = np.zeros((hi-lo)//2, dtype=np.uint32)
    for p in sources:
        if p == 2:
            continue
        first = max(p*p, ((lo+p-1)//p)*p)
        if first % 2 == 0:
            first += p
        ray = owners[(first-lo-1)//2::p]
        ray[ray == 0] = p
    return owners


def coefficients(low, upper, start, cells):
    # Every coefficient is bounded by the number of lower addresses. The radix
    # is larger than that bound, so no carry can enter another physical sum.
    dtype = "<u2" if len(low) < 2**16 else "<u4"
    assert len(low) < 2**(8*np.dtype(dtype).itemsize)
    def pack(flags):
        return gmpy2.mpz.from_bytes(flags.astype(dtype).tobytes(), "little")
    product = pack(low)*pack(upper)
    digits = len(low)+len(upper)-1
    data = product.to_bytes(digits*np.dtype(dtype).itemsize, "little")
    stop = start+30*cells
    assert 0 <= start < stop <= digits
    return np.frombuffer(data, dtype=dtype)[start:stop].reshape(cells, 30).astype(np.int64)


def local_factors():
    for p in primes_through(47):
        counts = [sum(a != 0 and (e-a)%p != 0 for a in range(p)) for e in range(p)]
        assert counts == [p-1]+[p-2]*(p-1)
        factors = [Fraction(p*n, (p-1)**2) for n in counts]
        assert sum(factors)/p == 1
        assert sum(v*v for v in factors)/p == 1+Fraction(1, (p-1)**3)


def meets_dispersion(n):
    bound = int(n.max())
    assert 25*bound*bound < 2**63
    return np.sum(n, axis=1)**2 > 4*np.sum(n*n, axis=1)


def native_replay(project):
    program = """import Goldbach.Research.FlickerFTDMTransmission
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
#eval show IO Unit from do
  for e in [14606,15026] do
    for i in List.range 240 do
      let a := 2160+i
      let row := pairedRead 210 e (readTDMBurauState 210 a)
      for s in [row.1,row.2] do
        let ns := [e,a,s.n,s.waveQuot,s.waveSlot,s.lpfDivisor,s.lpfCofactor,s.gpfDivisor,s.gpfCofactor,
          s.oscSample.freqR,s.oscSample.amplitudeSq,s.oscSample.phaseCb]
        IO.println <| String.intercalate "," (ns.map toString ++ [reprStr s.species14,reprStr s.pseudo9])
"""
    with TemporaryDirectory() as work:
        path = Path(work)/"RailReplay.lean"
        path.write_text(program)
        run = subprocess.run(["lake", "--no-cache", "env", "lean", "-DwarningAsError=true", str(path)],
                             cwd=project, capture_output=True, text=True)
        if run.returncode:
            raise RuntimeError(run.stdout+run.stderr)
    heads = {14606: {}, 15026: {}}
    seen = set()
    for line in run.stdout.splitlines():
        fields = line.split(",")
        e, a, n = map(int, fields[:3])
        assert e in heads and 2160 <= a < 2400 and n in (a, e-a)
        key = (e, a, n)
        assert key not in seen
        seen.add(key)
        fs = trial_factors(n)
        lpf, gpf = min(fs), max(fs)
        r = prod(p for p,v in fs.items() if v == 1)
        c = prod(p for p,v in fs.items() if v >= 3 and v % 2)
        assert list(map(int, fields[3:12])) == [*divmod(n,210), lpf,n//lpf,gpf,n//gpf,r,n//(r*c**3),c**3]
        fine, pseudo = (s.rsplit(".",1)[-1] for s in fields[12:])
        assert (fine,pseudo) == species(fs)
        if n == e-a and trial_factors(a) == {a: 1} and lpf > 7:
            heads[e][a] = dict(E=e, lower=a, upper=n, upper_quotient=n//210, upper_slot=n%210,
                               LPF=lpf, LPF_cofactor=n//lpf, GPF=gpf, GPF_cofactor=n//gpf,
                               R=r, S_squared=n//(r*c**3), C_cubed=c**3, exact_species=fine,
                               pseudo_species=pseudo, prime_pair=int(lpf == n))
    assert len(seen) == 960 and heads[14606].keys() == heads[15026].keys() and len(heads[14606]) == 8
    assert [sum(r["prime_pair"] for r in h.values()) for h in heads.values()] == [0,4]
    for a, left in heads[14606].items():
        right = heads[15026][a]
        assert left["upper_slot"] == right["upper_slot"] and left["upper_quotient"]+2 == right["upper_quotient"]
    return [r for h in heads.values() for r in h.values()]


def measure(y):
    end = (4*y+2)//3
    cells = end-y
    lo, hi = 9*y, 10*y
    ulo, uhi = 50*y, 60*end+60-lo
    primes = primes_through(isqrt(uhi-1))
    low = odd_prime_window(lo, hi, primes)
    upper = odd_prime_window(ulo, uhi, primes)
    owners = upper_owners(ulo, uhi, primes)
    assert np.array_equal(upper, owners == 0)
    head = (owners == 0) | (owners > HEAD)
    start = (60*y-lo-ulo-2)//2
    short = low[:min(y, SHORT_WIDTH)//2]
    n = coefficients(low, upper, start, cells)
    h = coefficients(low, head, start, cells)
    losses = coefficients(low, (owners > HEAD), start, cells)
    small = coefficients(short, upper, start, cells)
    assert np.array_equal(h-losses, n) and np.all(small <= n)
    # Seven cells advance the upper address by 420, or 210 entries of the odd bitmap.
    shared_upper = upper[:-210] & upper[210:]
    shared = coefficients(low, shared_upper, start, cells-7)
    assert np.all(shared <= n[:-7]) and np.all(shared <= n[7:])
    # Direct physical reflection independently checks every coefficient at small
    # scales and the first, middle and last cells of every larger band.
    checks = range(cells) if y <= 960 else (0, cells//2, cells-1)
    for block in checks:
        for j in range(30):
            d = start+30*block+j
            u = upper[d-len(low)+1:d+1][::-1]
            oh = head[d-len(low)+1:d+1][::-1]
            assert len(u) == len(low)
            assert n[block,j] == np.count_nonzero(low & u)
            assert h[block,j] == np.count_nonzero(low & oh)
            assert small[block,j] == np.count_nonzero(short & u[:len(short)])
            if block < cells-7:
                later = upper[d+210-len(low)+1:d+211][::-1]
                assert shared[block,j] == np.count_nonzero(low & u & later)

    for i in range(6):
        hits, heads, short_hits = n[:,i::6], h[:,i::6], small[:,i::6]
        den = np.maximum(1, heads)
        weights = (256*den.max(axis=1, keepdims=True)+den-1)//den
        raw, normalized = meets_dispersion(hits), meets_dispersion(hits*weights)
        pos = np.all(hits > 0, axis=1)
        assert not np.any((raw | normalized) & ~pos)
        kmin, jmin = np.unravel_index(np.argmin(hits), hits.shape)
        paired = shared[:,i::6]
        tk, tj = np.unravel_index(np.argmin(paired), paired.shape)
        yield dict(Y=y, first_k=y, end_k_exclusive=end, rail=2*i, cells=cells,
                   total_pairs=int(hits.sum()), sum_of_count_squares=int((hits*hits).sum()),
                   least_count=int(hits[kmin,jmin]), least_count_target=60*(y+int(kmin))+2*i+12*int(jmin),
                   positive_five=int(pos.sum()), raw_dispersion=int(raw.sum()),
                   head_weighted_dispersion=int(normalized.sum()), short_width=2*len(short),
                   short_minimum=int(short_hits.min()), transfer_cells=cells-7,
                   transfer_positive_five=int(np.all(paired>0, axis=1).sum()),
                   transfer_minimum=int(paired[tk,tj]),
                   transfer_minimum_target=60*(y+int(tk))+2*i+12*int(tj))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ledger", required=True, type=Path)
    parser.add_argument("--scales", nargs="+", type=int, default=SCALES)
    parser.add_argument("--lean-project", type=Path)
    parser.add_argument("--trace", type=Path)
    args = parser.parse_args()
    if any(y < 60 or y%2 for y in args.scales):
        parser.error("Each scale must be an even integer of at least 60.")
    if bool(args.lean_project) != bool(args.trace):
        parser.error("--lean-project and --trace are used together.")
    if args.trace and args.trace.resolve() == args.ledger.resolve():
        parser.error("The counts and the address trace require distinct paths.")
    local_factors()
    rows = []
    for y in args.scales:
        band = list(measure(y))
        rows.extend(band)
        print(f"Y={y}, {band[0]['cells']} cells, minima across all 30 offsets "
              f"{min(r['least_count'] for r in band)} full and {min(r['short_minimum'] for r in band)} short",
              flush=True)
    outputs = [(args.ledger, rows)]
    if args.trace:
        outputs.append((args.trace, native_replay(args.lean_project)))
    for path, records in outputs:
        with path.open("w", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=records[0], lineterminator="\n")
            writer.writeheader()
            writer.writerows(records)


if __name__ == "__main__":
    main()
