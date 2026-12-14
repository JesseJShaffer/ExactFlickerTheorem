"""Exact integer replay of the Gaussian phase-keyed FTDM proposal. Print JSON."""

import json
import sys
from collections import Counter
from dataclasses import dataclass
from itertools import product
from math import gcd, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "C4_Gamorial_LowFreq_v2"))
import v2_common as c


@dataclass(frozen=True)
class RowClock:
    row_step: int
    period: int
    slope: int

    @classmethod
    def from_divisor(cls, divisor):
        a, b = divisor
        if divisor == (0, 0):
            raise ValueError("The divisor must be nonzero")
        g = gcd(a, b)
        u, v = a // g, b // g
        q = u*u + v*v
        slope = (u * pow(v, -1, q)) % q if q > 1 else 0
        return cls(g, g*q, slope)

    def strikes(self, y, lo, hi):
        if y % self.row_step:
            return range(0)
        first = lo + (self.slope*y - lo) % self.period
        return range(first, hi + 1, self.period)


SPLIT = ((1, 2), (2, 1))


def compare_signed_scans():
    # Scan whole periods from shifted origins, on active and inactive rows.
    cases = [(pi, 5) for pi in SPLIT] + [((2, 3), 3), ((3, 2), 3),
                                         ((1, 1), 8), ((3, 0), 4)]
    tested = 0
    norm_five = []
    for pi, max_e in cases:
        divisor = (1, 0)
        phases = []
        for _ in range(max_e):
            divisor = c.gauss_mul(divisor, pi)
            clock = RowClock.from_divisor(divisor)
            h, g = clock.period, clock.row_step
            for y in sorted({-h, -g, -2, -1, 0, 1, 2, g, h}):
                lo = -h - 2*y - 3
                hi = lo + 2*h - 1
                native = [x for x in range(lo, hi+1) if c.b_pulse_gauss(divisor, (x, y))]
                assert list(clock.strikes(y, lo, hi)) == native
                tested += hi-lo+1
            if pi in SPLIT:
                phases.append(next(iter(clock.strikes(1, 0, h-1))))
        if pi in SPLIT:
            norm_five.append(phases)
    assert [row[:2] for row in norm_five] == [[3, 18], [2, 7]]
    return dict(native_pulse_comparisons=tested, source_depth_cases=sum(e for _, e in cases),
                norm5_phases_on_row_one=norm_five)


def compare_demodulation():
    # Two known channels, each either active or muted for the entire scan.
    def observation(active, y, xs):
        return tuple(sum(bit*c.b_pulse_gauss(pi, (x,y)) for bit, pi in zip(active, SPLIT)) for x in xs)

    masks = list(product((0, 1), repeat=2))
    def distinguishable(y, xs):
        return len({observation(mask, y, xs) for mask in masks})

    keys = [RowClock.from_divisor(pi).slope for pi in SPLIT]
    for mask in masks:
        signal = observation(mask, 1, range(5))
        assert tuple(signal[key] for key in keys) == mask
    cases = [distinguishable(0, range(5)), distinguishable(1, range(5)), distinguishable(1, range(2))]
    assert cases == [3, 4, 1]
    # Exchanging the two keys escapes the real-axis control and fails on y=1.
    assert observation((1, 0), 0, range(5)) == observation((0, 1), 0, range(5))
    assert observation((1, 0), 1, range(5)) != observation((0, 1), 1, range(5))
    return dict(possible_masks=4, distinct_axis_signals=cases[0], distinct_translated_signals=cases[1],
                distinct_signals_in_clip_x0_to1=cases[2])


def decode_shell(direction, squared_radius):
    # Direction ratios and a squared radius represent the proposed display without trigonometry.
    x, y, z = direction
    depth = isqrt(squared_radius)
    assert z > 0 and x % z == y % z == 0 and depth > 0 and depth*depth == squared_radius
    return (x//z, y//z), depth


def compare_disk(bound=10000):
    data = c.gauss_primes_and_factorizations(bound)
    rows = {z: {} for z in data["primaries"]}
    anchor = (-5, 5)
    limits = [(y, isqrt(bound-y*y)) for y in range(isqrt(bound)+1)]
    thresholds = clocks = 0
    for pi in data["primes"]:
        divisor = pi
        depth = 1
        while c.gauss_norm(divisor) <= bound:
            clock = RowClock.from_divisor(divisor)
            clocks += 1
            for y, max_x in limits:
                for x in clock.strikes(y, 1, max_x):
                    z = (x, y)
                    seen = rows[z]
                    assert seen.get(pi, 0) == depth-1
                    seen[pi] = depth
                    wave, slot = c.gauss_qr(z, anchor)
                    cofactor, rem = c.gauss_qr(z, divisor)
                    assert c.gauss_add(c.gauss_mul(anchor, wave), slot) == z
                    assert rem == (0,0) and c.gauss_mul(divisor, cofactor) == z
                    thresholds += 1
            divisor = c.gauss_mul(divisor, pi)
            depth += 1
    owners = multistrikes = max_owners = 0
    species = Counter()
    for z, decoded in rows.items():
        assert decoded == dict(data["factors_map"][z])
        sp = c.classify_exact_species_14(list(decoded.values()))
        assert sp == data["species14_map"][z]
        for (a, b), depth in decoded.items():
            # Scaled homogeneous representative of [a:b:1]. Scaling the ray preserves the key.
            assert decode_shell((depth*a, depth*b, depth), depth*depth) == ((a,b), depth)
        species[sp] += 1
        owners += len(decoded)
        multistrikes += len(decoded) >= 2
        max_owners = max(max_owners, len(decoded))
    assert rows[(5,0)] == dict.fromkeys(SPLIT, 1)
    assert rows[(1,0)] == {}
    return dict(norm_limit=bound, primary_addresses=len(rows), source_count=len(data["primes"]),
                source_power_clocks=clocks, threshold_strikes=thresholds, exact_source_depth_labels=owners,
                hemisphere_round_trips=owners,
                multiple_distinct_sources=multistrikes, maximum_sources_at_one_address=max_owners,
                occupied_fine_species=len(species), factor_profile_mismatches=0, species_mismatches=0)


if __name__ == "__main__":
    print(json.dumps(dict(signed_scan=compare_signed_scans(), demodulation=compare_demodulation(),
                          disk=compare_disk()), indent=2, sort_keys=True))
