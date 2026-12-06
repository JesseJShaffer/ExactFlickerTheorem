"""Fail-closed lane checks, including an independent new small-shell reference."""
from copy import deepcopy
from fractions import Fraction as F
from hashlib import sha256
from math import comb, isqrt
from pathlib import Path
import json

import adaptive
import run

HERE = Path(__file__).resolve().parent


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def check_algebra(algebra):
    rows = algebra['polynomials']
    need(len(rows) == 17, 'adaptive polynomial catalogue is incomplete')
    by = {p['name']: p for p in rows}
    for row in rows:
        c = row['coefficients']
        need(row['evidence_class'] == adaptive.TAG, 'algebra evidence class')
        need(row['d'] == len(c) - 1 and row['normalization'] == c[0], 'polynomial normalization')
        if row['pairs'] is not None:
            need(c == adaptive.pair_coefficients(row['pairs']), 'native root-pair coefficient mismatch')
        elif row['kind'] == 'certified Q2 coupling':
            weight = row['coupling_weight']
            need(0 <= weight <= row['maximum_safe_weight'] == 60, 'illegal Q2 coupling weight')
            base = adaptive.pair_coefficients([3, 7]) + [0, 0]
            lift = adaptive.lift(2, 7)['primitive_coefficients']
            need(c == [a + weight * b for a, b in zip(base, lift)], 'Q2 coupling polynomial')
        elif row['kind'] == 'certified Q3 coupling':
            weight = row['coupling_weight']
            need(0 <= weight <= row['maximum_safe_weight'] == 398361600, 'illegal Q3 coupling weight')
            base = adaptive.pair_coefficients([4, 7, 11, 16, 22])
            lift = adaptive.lift(3, 10)['primitive_coefficients'] + [0]
            need(c == [a + weight * b for a, b in zip(base, lift)], 'Q3 coupling polynomial')
        else:
            base = adaptive.tri(3) + [0, 0]
            need(c == [a + b for a, b in zip(base, [0, 0, 1, -3, 6, -10])], 'comparison polynomial')
        need(F(row['moment_l1']) == F(sum(abs(v) for v in c[1:]), c[0]), 'normalized moment amplification')
        need(row['rank_defects'] == [str(F(-adaptive.value(c, r), c[0])) for r in range(1, 33)], 'per-rank defects')
        root = row['root']
        p = adaptive.power_polynomial(c)
        need(root['integer_power_coefficients'] == p, 'canonical power polynomial')
        a, b = map(F, root['coarse_bracket'])
        need(0 < a <= b and b - a <= F(1, 256), 'coarse root localization')
        x = (a + b) / 2
        need(len(root['quartic_steps']) == 3, 'three recentered quartic steps required')
        for record, bits in zip(root['quartic_steps'], (32, 64, 128)):
            x, expected = adaptive.quartic_step(p, x, bits)
            need(record == expected, 'quartic recentering or dyadic snap altered')
        need(root['rational_pincer'] == adaptive.pincer(p, x), 'final RationalPincer sign certificate')
        need(root['rational_pincer']['sign_check_calls'] == 1, 'one final pincer')
        lo, hi = F(root['rational_pincer']['lower']), F(root['rational_pincer']['upper'])
        low = adaptive.negative_exponential(hi)[0]
        high = adaptive.negative_exponential(lo)[1]
        scale = root['alpha_denominator']
        expected = [low.numerator * scale // low.denominator, -(-high.numerator * scale // high.denominator)]
        need(root['alpha_numerators'] == expected, 'directed alpha bracket')
    need(len(algebra['shift_lifts']) == 50, 'shift-lift range')
    for row in algebra['shift_lifts']:
        need(row == adaptive.lift(row['m'], row['d']), 'shift-lift normalization')
    need(algebra['Q3_coupling']['positive_Q3_lower_cutter_weight_allowed'] == 0, 'rank-three coupling credit')
    return by


def check_cell(cell):
    q = cell['Q']
    need(len(q) == 16 and all(type(v) is int and v >= 0 for v in q), 'rank histogram')
    expected = [sum(n * comb(r, k) for r, n in enumerate(q) if r >= k) for k in range(12)]
    need(cell['M'] == expected and cell['K'] == q[0], 'moment/rank conservation')
    owner = cell['owner_split']
    need(len(owner) == 3 and all(type(v) is int and v >= 0 for v in owner), 'owner split')
    need(sum(owner) == expected[1], 'owner incidence conservation')
    need(owner[0] == expected[1] - expected[0] + q[0], 'earlier-owner count')
    need(owner[1] + owner[2] == expected[0] - q[0], 'first-owner count')
    need(owner[2] <= q[1], 'semiprime owner support')


def reference_small(case):
    """Independent direct factor raster on one new case, without packed states."""
    n = 100000
    need(case['N'] == n and case['W'] == 30030 and not case['inherited_histogram'], 'new reference carrier')
    lo, hi = n * n + 1, n * n + 2 * n + 1
    flags = bytearray(n + 1)
    primes = []
    for p in range(2, n + 1):
        if flags[p] == 0:
            primes.append(p)
            if p <= n // p:
                j = p * p
                while j <= n:
                    flags[j] = 1
                    j += p
    remaining = list(range(lo, hi))
    ranks, multiplicity = bytearray(2 * n), bytearray(2 * n)
    owners = [0] * (2 * n)
    for p in primes:
        x = ((lo + p - 1) // p) * p
        while x < hi:
            i = x - lo
            ranks[i] += 1
            if owners[i] == 0:
                owners[i] = p
            while remaining[i] % p == 0:
                remaining[i] //= p
                multiplicity[i] += 1
            x += p
    q = [[0] * 16 for _ in range(4)]
    owner = [[0] * 3 for _ in range(4)]
    for i, x in enumerate(range(lo, hi)):
        if owners[i] and owners[i] <= 13:
            continue
        half, chi = int(x > n * n + n), int(x % 4 == 3)
        k = 2 * half + chi
        rank = ranks[i]
        q[k][rank] += 1
        if rank:
            owner[k][0] += rank - 1
            depth = multiplicity[i] + int(remaining[i] > 1)
            owner[k][2 if depth == 2 else 1] += 1
    by = {s['name']: s for s in case['strata']}
    for half in range(2):
        for chi in range(2):
            target = by['half_' + str(half) + '_chiral_' + str(1 + 2 * chi)]
            need(q[2 * half + chi] == target['Q'], 'independent nibble-rank reference')
            need(owner[2 * half + chi] == target['owner_split'], 'independent semiprime-owner reference')


def check_receipt(receipt):
    need(receipt['evidence_class'] == 'complete_census', 'lane evidence class')
    need(receipt['archive_custody']['old_source_census_reruns'] == 0, 'old census must remain closed')
    raw = (HERE / 'archived_same_cases.json').read_bytes()
    need(sha256(raw).hexdigest() == run.ARCHIVE_SHA, 'archive custody')
    archive = {(c['N'], c['W']): c for c in json.loads(raw)['cases']}
    cross = (HERE / 'source_algebra_crosswalk.json').read_bytes()
    need(sha256(cross).hexdigest() == run.CROSSWALK_SHA, 'companion coefficient custody')
    by_poly = check_algebra(receipt['algebra'])
    expected_n = {base + off for base in (100000, 300000, 1000000, 3000000, 6000000, 10000000) for off in (0, 1)}
    cases = receipt['cases']
    need({(c['N'], c['W']) for c in cases} == {(n, w) for n in expected_n for w in (30030, 510510, 9699690)}, '36-case sweep domain')
    need(len(cases) == 36, 'duplicate physical case')
    inherited = 0
    for c in cases:
        n, w = c['N'], c['W']
        lo, hi = n * n + 1, n * n + 2 * n + 1
        need(c['axis'] == 'physical_m', 'physical axis')
        need(c['lo'] == c['phase_anchor'] == lo and c['hi_exclusive'] == hi, 'physical shell')
        need(c['pronic_seam'] == n*n+n, 'physical pronic seam')
        need(c['anchor_mod_W'] == lo % w, 'anchored phase residue')
        need(c['full_period_count'] == 2 * n // w and c['residual_width'] == 2 * n % w, 'anchored period count')
        need(c['full_period_end'] == lo + c['full_period_count'] * w, 'anchored period endpoint')
        need(c['raw_full_period_discrepancy'] == 0, 'raw head-period discrepancy')
        need(c['full_period_units'] == c['full_period_count'] * c['phi_W'], 'complete head units')
        need(c['counter_bytes'] == (c['phi_W'] + 1) // 2, 'nibble storage')
        need(c['isqrt_max_target'] == isqrt(hi - 1) <= c['prime_bank_max'], 'literal prime-bank horizon')
        need(c['active_source_cutoff'] == n, 'proper source cutoff')
        bank_max = c['prime_bank_max']
        need(bank_max >= 2 and all(bank_max % p for p in range(2, isqrt(bank_max) + 1)), 'bank maximum is an actual prime')
        need(c['moving_tail_populated'] == (n * n > w * w * w), 'moving-tail comparison')
        cap = c['rank_product_cap']
        product = 1
        for p in c['first_source_primes'][:cap]:
            product *= p
        need(product <= hi - 1 and product * c['first_source_primes'][cap] == c['first_forbidden_product'] > hi - 1, 'independent product rank cap')
        need(cap < 14, 'packed state capacity')
        strata = {s['name']: s for s in c['strata']}
        names = {'whole', 'half_0', 'half_1', 'chiral_1', 'chiral_3', 'anchored_full', 'residual'} | {'half_' + str(h) + '_chiral_' + str(t) for h in (0, 1) for t in (1, 3)}
        names |= {'phase_' + part + '_half_' + str(h) + '_chiral_' + str(t)
                  for part in ('full','residual') for h in (0,1) for t in (1,3)}
        need(len(c['phase_rank_cells']) == 8, 'full/sliver pronic/chiral masks')
        if c['inherited_histogram']:
            inherited += 1
            need(c['new_source_strikes'] == 0, 'no inherited whole-source replay')
            for old in archive[(n, w)]['cells']:
                s = strata['half_' + str(old['half']) + '_chiral_' + str(old['chiral_mod4'])]
                need(s['Q'] == old['Q'] and s['owner_split'] == old['owner_split'], 'inherited cell identity')
            if c['full_period_count'] and c['residual_width']:
                need(c['boundary_source_strikes'] > 0, 'new residual source measurement')
                need(c['runtime_coordinate_checks'] > c['boundary_source_strikes'], 'residual Wave/Shear checks')
                need(len(c['physical_tile_counts']) == 1, 'only inherited residual is newly streamed')
                need(c['physical_tile_counts'][0][0] == c['residual_units'], 'new residual unit count')
                need(c['physical_tile_counts'][0][1] == c['boundary_source_strikes'], 'new residual incidence count')
            else:
                need(c['boundary_source_strikes'] == 0, 'trivial residual identity')
        else:
            need(c['boundary_source_strikes'] == 0, 'new whole stream counted separately')
            need(c['strike_advance_divisions'] == 0, 'source stride arithmetic')
            need(c['runtime_coordinate_checks'] > c['new_source_strikes'] > 0, 'executing Wave/Shear checks')
            need(c['event_and_jump_capacity_bytes'] >= c['event_and_jump_bytes'], 'auxiliary allocation accounting')
            tiles = c['physical_tile_counts']
            need(len(tiles) == c['full_period_count'] + int(c['residual_width'] > 0), 'physical tile ledger')
            for j, t in enumerate(tiles):
                need(t[0] == (c['phi_W'] if j < c['full_period_count'] else c['residual_units']), 'tile unit count')
                need(t[2] + t[3] == t[0], 'tile chiral count')
            need(sum(t[1] for t in tiles) == c['new_source_strikes'], 'bucket/rank conservation')
        need(set(strata) == names, 'all requested physical strata')
        need(strata['anchored_full']['Q'] == [sum(x['data']['Q'][r] for x in c['phase_rank_cells'] if x['part']==0) for r in range(16)], 'full-period source aggregation')
        need(strata['residual']['Q'] == [sum(x['data']['Q'][r] for x in c['phase_rank_cells'] if x['part']==1) for r in range(16)], 'residual source aggregation')
        need(strata['whole']['Q'] == [a+b for a,b in zip(strata['anchored_full']['Q'],strata['residual']['Q'])], 'anchored rank partition conservation')
        need(strata['whole']['M'][0] == c['full_period_units'] + c['residual_units'], 'total head-clear units')
        for name, s in strata.items():
            check_cell(s)
            if name.startswith('phase_'):
                parts = name.split('_')
                part_lo = lo if parts[1] == 'full' else c['full_period_end']
                part_hi = c['full_period_end'] if parts[1] == 'full' else hi
                half_lo = lo if parts[3] == '0' else n*n+n+1
                half_hi = n*n+n+1 if parts[3] == '0' else hi
                length, divisor = max(0,min(part_hi,half_hi)-max(part_lo,half_lo)), 2
            elif name == 'whole':
                length, divisor = 2*n, 1
            elif name == 'anchored_full':
                length, divisor = c['full_period_count']*w, 1
            elif name == 'residual':
                length, divisor = c['residual_width'], 1
            elif name.startswith('chiral_'):
                length, divisor = 2*n, 2
            else:
                length, divisor = n, 2 if '_chiral_' in name else 1
            need(s['physical_interval_length'] == length and s['chiral_density_divisor'] == divisor, 'physical moment interval')
            need(F(s['density_factor']) == F(length*c['phi_W'],w*divisor), 'physical density normalization')
            need(max(r for r, count in enumerate(s['Q']) if count) <= cap if sum(s['Q']) else True, 'rank support')
            expected_polynomials = {'tri3','adapt3_a4','tri5','adapt5','tri7','adapt7'} if name.startswith('phase_') else set(by_poly)
            need({g['name'] for g in s['geodes']} == expected_polynomials, 'all polynomial comparisons')
            for g in s['geodes']:
                p = by_poly[g['name']]
                expected = run.geode_metrics(p, s['Q'], s['M'], F(s['density_factor']),
                    [(F(a, c['price_scale']), F(b, c['price_scale'])) for a, b in zip(c['price_low'], c['price_high'])],
                    [tuple(F(v, c['price_scale']) for v in row['possible_product_price_numerators']) for row in c['product_truncation']['moments']],
                    [tuple(F(v, c['price_scale']) for v in row['impossible_product_price_numerators']) for row in c['product_truncation']['moments']])
                need(g == expected, 'signed main/remainder or rank defect')
        for names2 in (('half_0', 'half_1'), ('chiral_1', 'chiral_3')):
            need(strata['whole']['Q'] == [sum(strata[name]['Q'][r] for name in names2) for r in range(16)], 'pronic/chiral conservation')
        rows = c['product_truncation']['moments']
        need(len(rows) == 12, 'product truncation degrees')
        for k, row in enumerate(rows):
            need(row['k'] == k, 'product moment index')
            a, b = row['impossible_product_price_numerators']
            p, q = row['possible_product_price_numerators']
            need(0 <= a <= b <= c['price_high'][k] and 0 <= p <= q <= c['price_high'][k], 'product component intervals')
            if k <= 2:
                need(a == b == 0, 'no impossible singleton or pair products')
            if k > cap:
                need(p == q == 0 and strata['whole']['M'][k] == 0, 'impossible-product support law')
        grow = c['growing_degree_diagnostic']
        need(grow['degree'] >= cap + 2 and grow['exact_polynomial_defect'] == 0, 'growing degree support identity')
        need(grow['integer_lower'] == strata['whole']['K'], 'growing degree exact finite enclosure')
    need(inherited == 12, 'certified reuse count')
    need(receipt['source_status']['original_w6_w7_scripts_available'], 'companion source crosswalk missing')
    need(not receipt['source_status']['new_lean_compilation_claimed'], 'no unsupported compilation claim')
    reference_small(next(c for c in cases if c['N'] == 100000 and c['W'] == 30030))
    return dict(evidence_class='complete_census', cases=36, inherited=12, new=24,
                root_certificates=17, shift_lifts=50, independent_reference_cells=4)


def negative_controls(receipt):
    mutations = [
        ('physical axis', lambda r: r['cases'][0].__setitem__('axis', 'reciprocal_v')),
        ('anchored phase', lambda r: r['cases'][0].__setitem__('full_period_count', 0)),
        ('owner split', lambda r: r['cases'][0]['strata'][0]['owner_split'].__setitem__(0, 0)),
        ('bank horizon', lambda r: r['cases'][0].__setitem__('prime_bank_max', 1)),
        ('root pincer', lambda r: r['algebra']['polynomials'][0]['root']['rational_pincer'].__setitem__('lower', '3')),
        ('coupling legality', lambda r: r['algebra']['polynomials'][11].__setitem__('coupling_weight', 61)),
        ('Q3 coupling legality', lambda r: r['algebra']['polynomials'][16].__setitem__('coupling_weight', 398361601)),
        ('impossible pairs', lambda r: r['cases'][0]['product_truncation']['moments'][2]['impossible_product_price_numerators'].__setitem__(1, 1)),
    ]
    for name, mutation in mutations:
        broken = deepcopy(receipt)
        mutation(broken)
        try:
            check_receipt(broken)
        except (ValueError, AssertionError, KeyError):
            continue
        raise ValueError('negative control accepted: ' + name)
    return len(mutations)


def validate():
    return check_receipt(json.loads((HERE / 'receipt.json').read_text()))


if __name__ == '__main__':
    receipt = json.loads((HERE / 'receipt.json').read_text())
    result = check_receipt(receipt)
    result['negative_controls'] = negative_controls(receipt)
    print(json.dumps(result, sort_keys=True))
