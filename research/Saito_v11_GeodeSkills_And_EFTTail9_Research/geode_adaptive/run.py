"""Deterministic adaptive Geode lane; only new physical cases are streamed."""
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

import adaptive

HERE = Path(__file__).resolve().parent
ARCHIVE_SHA = 'b8aab750b0ee95c79681de3b57dfc9d96141b9cbcde6b3f430e4a226d665eb13'
CROSSWALK_SHA = '01b974c026447a9407d8361d6df45f9d564f7a03b1b894f6745295f5d90df428'
TAG = 'complete_census'


def interval_text(bounds):
    return [str(value) for value in bounds]


def signed_sum(coefficients, bounds):
    low = high = F(0)
    for a, (b, c) in zip(coefficients, bounds):
        if a >= 0:
            low += a * b
            high += a * c
        else:
            low += a * c
            high += a * b
    return low, high


def moments(q):
    return [sum(n * comb(r, j) for r, n in enumerate(q) if r >= j) for j in range(12)]


def sum_cells(cells):
    return dict(Q=[sum(c['Q'][r] for c in cells) for r in range(16)],
                owner_split=[sum(c['owner_split'][j] for c in cells) for j in range(3)])


def product_partition(case):
    scale = case['price_scale']
    upper = case['hi_exclusive'] - 1
    bands = case['product_bands']
    # Each count vector preserves distinct-source choices inside each band.
    low = [[0] * 12 for _ in range(3)]
    high = [[0] * 12 for _ in range(3)]
    vectors = [0, 0, 0]
    min_products = []
    max_products = []
    for b in bands:
        minimum = maximum = 1
        a = [1]
        z = [1]
        for p in b['first']:
            minimum = min(upper + 1, minimum * p)
            a.append(minimum)
        for p in reversed(b['last']):
            maximum = min(upper + 1, maximum * p)
            z.append(maximum)
        min_products.append(a)
        max_products.append(z)

    def visit(index, degree, minimum, maximum, mass_low, mass_high):
        if index == len(bands):
            kind = 1 if minimum > upper else 0 if maximum <= upper else 2
            low[kind][degree] += mass_low
            high[kind][degree] += mass_high
            vectors[kind] += 1
            return
        b = bands[index]
        cap = min(11 - degree, b['count'])
        for j in range(cap + 1):
            next_low = mass_low * b['low'][j] // scale
            next_high = -(-mass_high * b['high'][j] // scale)
            visit(index + 1, degree + j,
                  min(upper + 1, minimum * min_products[index][j]),
                  min(upper + 1, maximum * max_products[index][j]), next_low, next_high)

    visit(0, 0, 1, 1, scale, scale)
    rows = []
    for k in range(12):
        elo, ehi = case['price_low'][k], case['price_high'][k]
        assert sum(a[k] for a in low) <= ehi
        assert sum(a[k] for a in high) >= elo
        ilo = max(0, low[1][k], elo - high[0][k] - high[2][k])
        ihi = min(ehi, high[1][k] + high[2][k], ehi - low[0][k])
        flo = max(0, low[0][k], elo - ihi)
        fhi = min(ehi, high[0][k] + high[2][k], ehi - ilo)
        assert 0 <= ilo <= ihi and 0 <= flo <= fhi
        if k <= 2:
            assert ilo == ihi == 0
        rows.append(dict(evidence_class=TAG, k=k,
                         possible_product_price_numerators=[flo, fhi],
                         impossible_product_price_numerators=[ilo, ihi],
                         unresolved_band_mass_numerators=[low[2][k], high[2][k]],
                         classified_feasible_numerators=[low[0][k], high[0][k]],
                         classified_impossible_numerators=[low[1][k], high[1][k]]))
    return dict(evidence_class=TAG, price_scale=scale, target_upper=upper,
                method='directed eight-band distinct-product classification',
                band_vector_counts=dict(feasible=vectors[0], impossible=vectors[1], unresolved=vectors[2]),
                moments=rows, exact_subset_enumeration_claimed=False,
                scope='All undecided count vectors retain explicit mass; feasible products still carry physical head, phase, and interval discrepancies.')


def geode_metrics(poly, q, mu, density, full_price, possible, impossible):
    c = poly['coefficients']
    norm = c[0]
    actual = sum(a * b for a, b in zip(c, mu))
    defect = norm * q[0] - actual
    rank_terms = [[r, n, -adaptive.value(c, r), -adaptive.value(c, r) * n]
                  for r, n in enumerate(q) if r and n and adaptive.value(c, r)]
    assert all(a[2] >= 0 for a in rank_terms)
    assert sum(a[3] for a in rank_terms) == defect >= 0
    main = tuple(density * x for x in signed_sum(c, full_price))
    error = F(actual) - main[1], F(actual) - main[0]
    imp_sum = signed_sum(c, impossible)
    imp_error = -density * imp_sum[1], -density * imp_sum[0]
    possible_main = tuple(density * x for x in signed_sum(c, possible))
    shear_error = F(actual) - possible_main[1], F(actual) - possible_main[0]
    # Correlation is retained in the defining identity; interval addition may widen.
    assert imp_error[0] + shear_error[0] <= error[1]
    assert imp_error[1] + shear_error[1] >= error[0]
    ratio = absolute = None
    if main[0] > 0:
        endpoints = [a / b for a in error for b in main]
        ratio = min(endpoints), max(endpoints)
        minimum = 0 if ratio[0] <= 0 <= ratio[1] else min(abs(x) for x in ratio)
        absolute = F(minimum), max(abs(x) for x in ratio)
    return dict(evidence_class=TAG, name=poly['name'], d=poly['d'],
                actual_numerator=actual, normalization=norm,
                integer_lower=max(0, -(-actual // norm)),
                exact_rank_defect=defect, per_rank_defect=rank_terms,
                normalized_main_bounds=interval_text([x / norm for x in main]),
                normalized_error_bounds=interval_text([x / norm for x in error]),
                signed_error_over_main=None if ratio is None else interval_text(ratio),
                absolute_error_over_main=None if absolute is None else interval_text(absolute),
                main_positive=main[0] > 0,
                error_strictly_above_negative_main=(actual > 0),
                impossible_product_error_bounds=interval_text([x / norm for x in imp_error]),
                feasible_product_phase_error_bounds=interval_text([x / norm for x in shear_error]),
                decomposition_scope='rigorous directed component intervals with unresolved product-band mass retained')


def reduce_case(case, archived, polynomials):
    n, w = case['N'], case['W']
    if case['inherited_histogram']:
        prior = archived[(n, w)]
        assert prior['source_count'] == case['source_count']
        assert prior['reciprocal_source_price_scale'] == case['price_scale']
        assert prior['reciprocal_source_sums_bounds'] == [list(x) for x in zip(case['price_low'][:8], case['price_high'][:8])]
        native = prior['cells']
        case['histogram_provenance'] = 'whole histogram from verified v10 custody; the old whole-source raster is not executed'
        if case['full_period_count'] == 0:
            boundary = [dict(half=x['half'], chiral_mod4=x['chiral_mod4'],
                             data=dict(evidence_class=TAG, Q=x['Q'], owner_split=x['owner_split']))
                        for x in native]
            case['boundary_measurement_kind'] = 'identity: residual is the archived whole'
        elif case['residual_width'] == 0:
            boundary = [dict(half=x['half'], chiral_mod4=x['chiral_mod4'],
                             data=dict(evidence_class=TAG, Q=[0]*16, owner_split=[0]*3))
                        for x in native]
            case['boundary_measurement_kind'] = 'identity: residual is empty'
        else:
            boundary = [dict(half=x['half'], chiral_mod4=x['chiral_mod4'], data=x['data'])
                        for x in case['phase_rank_cells'] if x['part'] == 1]
            case['boundary_measurement_kind'] = 'new source raster only on the previously unmeasured residual interval'
        case['boundary_residual_cells'] = boundary
        phase_cells = []
        for x in native:
            tail = next(b['data'] for b in boundary if b['half'] == x['half'] and b['chiral_mod4'] == x['chiral_mod4'])
            full_q = [a-b for a,b in zip(x['Q'], tail['Q'])]
            full_owner = [a-b for a,b in zip(x['owner_split'], tail['owner_split'])]
            assert all(v >= 0 for v in full_q + full_owner)
            phase_cells.append(dict(part=0, half=x['half'], chiral_mod4=x['chiral_mod4'],
                                    data=dict(evidence_class=TAG, Q=full_q, owner_split=full_owner)))
            phase_cells.append(dict(part=1, half=x['half'], chiral_mod4=x['chiral_mod4'], data=tail))
        case['phase_rank_cells'] = sorted(phase_cells, key=lambda x:(x['part'],x['half'],x['chiral_mod4']))
        case['phase_partition_scope'] = 'anchored full cells equal certified archived totals minus the residual cells; old whole source census not rerun'
    else:
        native = []
        for half in range(2):
            for chi in (1, 3):
                selected = [x['data'] for x in case['phase_rank_cells']
                            if x['half'] == half and x['chiral_mod4'] == chi]
                native.append(dict(half=half, chiral_mod4=chi, **sum_cells(selected)))
        case['histogram_provenance'] = 'new nibble-packed forward-bucket complete source census'
        case['phase_partition_scope'] = 'new anchored full-period and residual source histograms retained'
    partition = product_partition(case)
    case['product_truncation'] = partition
    scale = case['price_scale']
    full_price = [(F(a, scale), F(b, scale)) for a, b in zip(case['price_low'], case['price_high'])]
    possible = [tuple(F(v, scale) for v in row['possible_product_price_numerators']) for row in partition['moments']]
    impossible = [tuple(F(v, scale) for v in row['impossible_product_price_numerators']) for row in partition['moments']]
    descriptions = [('whole', native, 2 * n, 1)]
    for half in range(2):
        descriptions.append(('half_' + str(half), [x for x in native if x['half'] == half], n, 1))
    for chi in (1, 3):
        descriptions.append(('chiral_' + str(chi), [x for x in native if x['chiral_mod4'] == chi], 2 * n, 2))
    for x in native:
        descriptions.append(('half_' + str(x['half']) + '_chiral_' + str(x['chiral_mod4']), [x], n, 2))
    for part in range(2):
        selected = [x['data'] for x in case['phase_rank_cells'] if x['part'] == part]
        length = case['full_period_count'] * w if part == 0 else case['residual_width']
        descriptions.append(('anchored_full' if part == 0 else 'residual', selected, length, 1))
    for record in case['phase_rank_cells']:
        part, half, chi = record['part'], record['half'], record['chiral_mod4']
        part_lo = case['lo'] if part == 0 else case['full_period_end']
        part_hi = case['full_period_end'] if part == 0 else case['hi_exclusive']
        half_lo = case['lo'] if half == 0 else case['pronic_seam'] + 1
        half_hi = case['pronic_seam'] + 1 if half == 0 else case['hi_exclusive']
        length = max(0, min(part_hi, half_hi) - max(part_lo, half_lo))
        name = 'phase_' + ('full' if part == 0 else 'residual') + '_half_' + str(half) + '_chiral_' + str(chi)
        descriptions.append((name, [record['data']], length, 2))
    strata = []
    for name, selected, length, chiral_den in descriptions:
        data = sum_cells(selected)
        q, owner = data['Q'], data['owner_split']
        mu = moments(q)
        assert mu[1] == sum(owner)
        density = F(length * case['phi_W'], w * chiral_den)
        selected_polynomials = polynomials
        if name.startswith('phase_'):
            selected_polynomials = [p for p in polynomials if p['name'] in ('tri3','adapt3_a4','tri5','adapt5','tri7','adapt7')]
        strata.append(dict(evidence_class=TAG, name=name, physical_interval_length=length,
                           chiral_density_divisor=chiral_den, Q=q, M=mu, K=q[0],
                           owner_split=owner, density_factor=str(density),
                           geodes=[geode_metrics(poly, q, mu, density, full_price, possible, impossible)
                                   for poly in selected_polynomials]))
    case['strata'] = strata
    policy = next(d for d in (3, 5, 7, 9, 11) if d >= case['rank_product_cap'] + 2)
    selected = next(x for x in strata[0]['geodes'] if x['name'] == 'tri' + str(policy))
    assert selected['exact_rank_defect'] == 0
    case['growing_degree_diagnostic'] = dict(evidence_class=TAG, degree=policy,
        selection='smallest tested odd d with d>=independent product rank cap+2; selected without target Q',
        exact_polynomial_defect=selected['exact_rank_defect'], integer_lower=selected['integer_lower'],
        scope='finite rank-support identity; independent unseen-shell moment supply remains required')
    return case


def summary(cases):
    out = []
    for c in cases:
        by = {p['name']: p for p in c['strata'][0]['geodes']}
        comparisons = []
        for a, b in [('tri3', 'adapt3_a4'), ('tri5', 'adapt5'), ('tri7', 'adapt7'),
                     ('adapt5', 'adapt5_Q2_4_4'), ('adapt11_b', 'adapt11_b_Q3_4_4')]:
            first, second = by[a], by[b]
            old, new = first['absolute_error_over_main'], second['absolute_error_over_main']
            improved = old is not None and new is not None and F(new[1]) < F(old[0])
            comparisons.append(dict(baseline=a, candidate=b, absolute_error_ratio_strictly_improved=improved,
                                    baseline_lower=first['integer_lower'], candidate_lower=second['integer_lower']))
        out.append(dict(evidence_class=TAG, N=c['N'], W=c['W'], K=c['strata'][0]['K'],
                        complete_periods=c['full_period_count'], residual_width=c['residual_width'],
                        inherited=c['inherited_histogram'], comparisons=comparisons,
                        growing_degree=c['growing_degree_diagnostic']['degree']))
    return out


def derive():
    archive_bytes = (HERE / 'archived_same_cases.json').read_bytes()
    assert sha256(archive_bytes).hexdigest() == ARCHIVE_SHA
    archive = json.loads(archive_bytes)
    archived = {(c['N'], c['W']): c for c in archive['cases']}
    algebra = adaptive.derive()
    cross_bytes = (HERE / 'source_algebra_crosswalk.json').read_bytes()
    assert sha256(cross_bytes).hexdigest() == CROSSWALK_SHA
    crosswalk = json.loads(cross_bytes)
    by_name = {p['name']: p for p in algebra['polynomials']}
    for row in crosswalk['root_pair_rows']:
        own = by_name[row['name']]['coefficients']
        assert all(a * row['source_denominator'] == b * own[0]
                   for a, b in zip(own, row['source_primitive_coefficients']))
    for row in crosswalk['shift_lift_rows']:
        own = adaptive.lift(row['m'], row['d'])
        assert own['primitive_coefficients'] == row['prim_binom_coeffs']
        assert own['primitive_denominator'] == row['den_prim']
    with TemporaryDirectory(prefix='saito-v11-geode-') as temp:
        exe = Path(temp) / 'stream'
        subprocess.run(['g++', '-std=c++20', '-O3', '-UNDEBUG', str(HERE / 'stream.cpp'), '-o', str(exe)], check=True)
        raw = subprocess.check_output([str(exe)], text=True)
    cases = [reduce_case(c, archived, algebra['polynomials']) for c in json.loads(raw)]
    cases.sort(key=lambda c: (c['N'], c['W']))
    assert len(cases) == 36 and sum(c['inherited_histogram'] for c in cases) == 12
    for n in sorted({c['N'] for c in cases}):
        assert len({c['strata'][0]['K'] for c in cases if c['N'] == n}) == 1
    witness = next(c for c in cases if c['N'] == 6000001 and c['W'] == 9699690)
    assert witness['full_period_count'] == 1 and witness['residual_width'] == 2300312
    return dict(evidence_class=TAG, mission='v11-T1',
        archive_custody=dict(input_sha256=ARCHIVE_SHA, original_receipt_sha256=archive['source_sha256'],
                            inherited_cases=12, new_cases=24, old_source_census_reruns=0,
                            new_inherited_residual_measurements=sum(c['inherited_histogram'] and c['boundary_source_strikes']>0 for c in cases),
                            boundary_source_strikes=sum(c['boundary_source_strikes'] for c in cases)),
        algebra=algebra, cases=cases, comparison_summary=summary(cases),
        open_interface='LMT-GUARD-16: a uniform physical remainder supplier remains open; no universal head or degree barrier is asserted',
        engine_contract=dict(evidence_class=TAG, counter_bits=4,
            nibble_states='0 clear; 1 rank-one semiprime; 2 rank-one composite cofactor; r+1 for rank r>=2',
            stride_kernel='forward cofactor wheel gaps, prepriced tile jumps, carried ordinary and peeled coordinates',
            hot_strike_advance_divisions=0, counters_at_13_primorial_bytes=2880,
            auxiliary_memory_reported_separately=True,
            owner_split_proof='With complete proper sources, rank>=2 forces a composite first-owner cofactor. At rank one p, the cofactor is composite exactly when p divides it and it is not p.'),
        source_status=dict(skill='mission/geodeSkills.MD',
            native_lean='sources/phase5/PhaseFiveMultiFaceAndTriangularGeode.lean',
            declarations=['triangularGeode', 'triangular_geode_odd_minorant', 'triangular_geode_even_majorant'],
            original_w6_w7_scripts_available=True, source_algebra_crosswalk_sha256=CROSSWALK_SHA,
            original_source_sha256=crosswalk['source_files_sha256'],
            original_root_pair_constructor_matches=11, original_shift_lift_matches=18,
            new_lean_compilation_claimed=False))


if __name__ == '__main__':
    result = derive()
    text = json.dumps(result, sort_keys=True, indent=2) + '\n'
    path = HERE / 'receipt.json'
    if '--write' in sys.argv:
        path.write_text(text)
    else:
        assert path.read_text() == text
    print('Adaptive Geode lane: 36 cases, 24 new physical streams, 12 certified inherited cases.')
