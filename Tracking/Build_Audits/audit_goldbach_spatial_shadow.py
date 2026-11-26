"""Replay Stage 11 cofactor debits on physical primorial copies and reflected prime banks."""

from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from math import gcd, isqrt
from pathlib import Path
import sys

from audit_goldbach_signed_track_regression import prime_interval


ROOT = Path(__file__).resolve().parents[2]
PACKAGE = ROOT / 'research/5UP_Stage11_Generalized_SpatialTemporal_v0_2_Package'
WHEEL = 210


def load_field_engine():
    path = PACKAGE / '5UP_Stage11_SpatialTemporal_VoidCapacity_v0_2.py'
    spec = spec_from_file_location('stage11_spatial_field_audit', path)
    module = module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def descend(tile, weights):
    """Cut the first positive physical wave at successively smaller primorial boundaries."""
    lo, hi = tile * WHEEL, (tile + 1) * WHEEL
    prefix = [0]
    for n in range(lo, hi):
        prefix.append(prefix[-1] + weights.get(n, 0))
    origin = lo
    while hi - lo > 1:
        mid = (lo + hi) // 2
        for step in (30, 6, 2, 1):
            cuts = (mid // step * step, (mid // step + 1) * step)
            inside = [cut for cut in cuts if lo < cut < hi]
            if inside:
                cut = min(inside, key=lambda n: (abs(n-mid), n))
                break
        if prefix[cut-origin] > prefix[lo-origin]:
            hi = cut
        else:
            lo = cut
    assert weights[lo] == 1
    return lo


def measure(field, coordinates, oracle):
    """Accumulate on (wave copy, phase); consult the independent prime mask afterwards."""
    raw, second = 0, 0
    shadows = Counter()
    tile = Counter()
    half_waves = Counter()
    pressure = field.pressure[WHEEL]
    for n in coordinates:
        i = n - field.A
        count = pressure[i]
        assert count <= 2
        if field.rough[i]:
            assert count <= 1
        elif count:
            shadows[count] += 1
        mass = field.rough[i] - count
        tile[n // WHEEL] += mass
        if mass:
            half_waves[n // 3] += mass
        raw += mass
        second += mass*mass
    tiled = sum(max(0, value) for value in tile.values())
    selected = next((k for k in sorted(tile) if tile[k] > 0), None)
    witness = None
    if selected is not None:
        weights = {n: field.rough[n-field.A] - pressure[n-field.A] for n in coordinates
                   if n // WHEEL == selected}
        witness = descend(selected, weights)
    corrected = raw + shadows[1] + 2*shadows[2]
    energy_floor = max(0, (second+2*raw+2)//3)
    actual = sum(oracle(n) for n in coordinates)
    assert max(0, raw) <= tiled <= corrected == actual
    assert energy_floor <= actual and second+raw == 2*(actual+shadows[2])
    assert sum(max(0, value) for value in half_waves.values()) == actual
    assert witness is None or oracle(witness)
    return raw, tiled, shadows[1], shadows[2], actual, witness, energy_floor


def check_reciprocals(engine, field, sources):
    """Check every quotient on selected owner rows against the physical head."""
    q_list = [q for q in sources if field.z < q <= field.S]
    if not q_list:
        return
    # Include early, middle and last owners; the indices are chosen before reading addresses.
    rows = {q_list[(len(q_list)-1)*i//8] for i in range(9)}
    for q in sorted(rows):
        horizon = isqrt(field.B // q)
        assert horizon <= field.z
        primes = [p for p in sources if p <= horizon]
        low, high = engine.q_cofactor_interval(field.S, field.A, field.B, q)
        for r in range(low, high+1):
            if gcd(r, WHEEL) != 1:
                continue
            factor = next((p for p in primes if r % p == 0), None)
            assert bool(field.rough[q*r-field.A]) == (factor is None)
            if factor is not None:
                assert 11 <= factor and q*11**2 <= field.B


def main():
    engine = load_field_engine()
    shells = (33, 177, 316, 6715, 9489, 10475, 19610, 50000, 100000, 1000000)
    # Twice the horizon supplies the research reader's successor sentinel by Bertrand.
    sources = engine.prime_sources(2*(max(shells)+12))
    independent = prime_interval(0, 2*(max(shells)+12))
    assert sources == [p for p in range(2, 2*(max(shells)+12)+1) if independent(p)]
    # The archived single-shell CLI uses a fixed +40 to supply that sentinel.
    short = engine.prime_sources(19610+40)
    assert short[-1] == 19609 and next(p for p in sources if p >= 19610) == 19661
    try:
        standalone = engine.build_field(19610, short, (WHEEL,))
    except ValueError as exc:
        assert 'complete ordered prime source' in str(exc)
        print('S=19610 archived +40 sentinel rejected the complete prime prefix through S')
    else:
        assert standalone.initial_margin(WHEEL) == -201
        print('S=19610 engine accepted the complete prime prefix through S')
    totals = Counter()
    for s in shells:
        field = engine.build_field(s, sources, (WHEEL,))
        oracle = prime_interval(field.A, field.B)
        check_reciprocals(engine, field, sources)
        whole = range(field.A, field.B+1)
        initial = measure(field, whole, oracle)
        print('shell S, raw, tiled, one-shadow, double-shadow, exact, witness, quadratic floor', s, *initial)
        if s == 9489:
            assert (initial[0], initial[4]) == (-70, 1014)
            staged = engine.field_after_owner_steps(field, WHEEL, 14)
            after = measure(staged, whole, oracle)
            assert after[0] == 6 and after[1] >= initial[1]
            print('same shell after 14 owners', *after)
        donors = [p for p in sources if p <= s+12]
        for offset in range(0, 12, 2):
            target = s*(s+1)+offset
            for sign, kind in ((-1, 'sum'), (1, 'difference')):
                addresses = [target+sign*p for p in donors if field.A <= target+sign*p <= field.B]
                raw, tiled, singles, doubles, exact, witness, floor2 = measure(field, addresses, oracle)
                totals[kind, 'targets'] += 1
                totals[kind, 'raw positive'] += int(raw > 0)
                totals[kind, 'tiled positive'] += int(tiled > 0)
                totals[kind, 'quadratic positive'] += int(floor2 > 0)
                totals[kind, 'corrected positive'] += int(exact > 0)
                if witness is not None:
                    assert independent(abs(witness-target))
                if tiled == 0:
                    for width in (30, 6, 3):
                        cells = Counter()
                        for n in addresses:
                            i = n-field.A
                            cells[n//width] += field.rough[i]-field.pressure[WHEEL][i]
                        floor = sum(max(0, margin) for margin in cells.values())
                        print('refined target, branch, width, floor, exact', target, kind, width, floor, exact)
                        if floor > 0:
                            break
                if s in (9489, 100000, 1000000) and offset == 0:
                    print('target, branch, raw, tiled, one-shadow, double-shadow, exact, witness, quadratic floor',
                          target, kind, raw, tiled, singles, doubles, exact, witness, floor2)
    print('donor totals', sorted(totals.items()))


if __name__ == '__main__':
    main()
