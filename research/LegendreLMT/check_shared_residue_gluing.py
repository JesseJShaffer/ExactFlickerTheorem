"""Reprice a native factorial crest after joining physical residue faces."""
import json
from collections import defaultdict
from pathlib import Path

from check_crest_energy import raster
from check_bareiss_crests import crest_profile


def grouped_components(entries):
    groups = defaultdict(dict)
    for d, coefficient in entries.items():
        a = 1
        for p in (2, 3, 5):
            if d % p == 0:
                a *= p
        groups[d // a][d] = coefficient
    return groups


def run():
    prior = json.loads(Path(__file__).with_name('receipt_bareiss_crests.json').read_text())
    row = prior['banks']['510510_17']
    period = row['period']
    denominator = row['coefficient_denominator']
    entries = {int(d): b for d, b in row['coefficient_numerators'].items()}
    assert period == 510510 and len(entries) == 128
    groups = grouped_components(entries)
    assert len(groups) == 16 and set(groups) == set((1, 7, 11, 13, 77, 91, 143, 1001,
                                                     17, 119, 187, 221, 1309, 1547, 2431, 17017))
    # One integer at each physical residue. Each component is its exact divisor-pulse sum.
    combined = [0] * (period + 1)
    phase_mins = {}
    named = {}
    reads = 0
    for b, subset in sorted(groups.items()):
        jumps = raster(subset, period)
        h = 0
        phase_min = None
        residues = [None] * 13
        for j in range(1, period + 1):
            h += jumps[j]
            combined[j] += h
            if j > 840 and j % 30 == 0:
                phase_min = h if phase_min is None else min(phase_min, h)
                z = j % 13
                residues[z] = h if residues[z] is None else min(residues[z], h)
            reads += 1
        assert phase_min is not None and all(v is not None for v in residues)
        phase_mins[b] = phase_min
        if b in (13, 91, 143):
            named[b] = residues
    selected = [j for j in range(841, period + 1) if j % 30 == 0]
    actual = min(combined[j] for j in selected)
    independent = sum(phase_mins.values())
    glued_13 = min(sum(named[b][z] for b in (13, 91, 143)) for z in range(13))
    separate_13 = sum(min(named[b]) for b in (13, 91, 143))
    assert independent <= actual and separate_13 <= glued_13
    full_jumps = raster(entries, period)
    height = 0
    for j in range(1, period + 1):
        height += full_jumps[j]
        assert height == combined[j]
    assert height == 0
    profile, _, _, _ = crest_profile(period, denominator, entries, 840)
    assert profile[-2].numerator * denominator == min(combined) * profile[-2].denominator
    assert profile[-1].numerator * denominator == max(combined) * profile[-1].denominator
    # The existing JointPrefixEnvelope already uses the exact complete-period
    # extrema. Face gluing cannot improve that same scalar input a second time.
    return dict(all_checks_ok=True, bank='510510_17', period=period,
                native_operator_receipts=dict(
                    factorial_divisor_pulse_reads=reads,
                    physical_shared_phase_addresses=len(selected),
                    exact_crest_height_replays=period),
                component_count=len(groups), physical_component_reads=reads,
                head_residue=0, clip_start=841, phase_address_count=len(selected),
                independent_minimum=[independent, denominator],
                shared_minimum=[actual, denominator],
                shared_gain=[actual-independent, denominator],
                three_component_independent=[separate_13, denominator],
                three_component_glued=[glued_13, denominator],
                three_component_gain=[glued_13-separate_13, denominator],
                exact_global_minimum=[min(combined), denominator],
                exact_global_maximum=[max(combined), denominator],
                joint_prefix_frontier_improvement=[0, 1],
                joint_prefix_net_ratio_thousandths=1035,
                reason='The existing dual already uses the exact period extrema; a conditional prime-phase constraint is required for a stronger dual.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required.')
    print(json.dumps(run(), indent=2, sort_keys=True))
