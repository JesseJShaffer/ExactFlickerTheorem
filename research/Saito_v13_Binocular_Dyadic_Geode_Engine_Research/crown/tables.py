"""Lossless long-form exports of the exact data in the W2 receipt."""
from csv import writer
from io import StringIO


def make(rows):
    table = StringIO(newline='')
    out = writer(table, lineterminator='\n')
    it = iter(rows)
    first = next(it)
    fields = list(first)
    out.writerow(fields)
    out.writerow(first.values())
    for row in it:
        assert list(row) == fields
        out.writerow(row.values())
    return table.getvalue().encode()


def zones(doc):
    for entry in doc['single'].values():
        for ramp in entry['ramp_rows']:
            data = ramp['full_polynomials']
            for family, case in sorted(data['scores'].items()):
                face, window = family.split('/')
                for zone, values in zip(data['zone_names'], case['zones']):
                    yield dict(evidence_class='CERTIFIED_FINITE', N=data['N'], R=data['R'],
                               z=data['z'], face=face, window=window, zone=zone,
                               **values, signed_count_lower=case['peak_converted_count_lower'],
                               main_minus_all_l1_over_mass=case['certified_main_minus_all_l1_over_mass'])


def cutoff_cases(case):
    for criterion in ['exact_EM', 'canonical_main_only']:
        for family in ['Rosser', 'subtree']:
            yield criterion, family, 'untouched', case[criterion][family]
    for family, charges in case.get('single_shell_deduction', {}).items():
        for upper in ['U4', 'U6', 'bounded_U4', 'bounded_U6']:
            yield 'exact_EM', family, upper, charges[upper]


def heads(doc):
    for entry in doc['single'].values():
        cases = [*entry['single_controls'].values(), *(r['support'] for r in entry['ramp_rows'])]
        for case in cases:
            for criterion, family, upper, record in cutoff_cases(case):
                yield dict(evidence_class='CERTIFIED_FINITE', N=case['N'], Q=case['Q'], R=case['R'],
                           window=case['window'], criterion=criterion, family=family, wing_upper=upper,
                           z=record['largest_integer_z'], last_prime=record['last_positive_prime'],
                           positive_heads=record['positive_prefix_count'], tested=record['number_scanned'],
                           count_lower=record['lower_count_at_last_positive'],
                           wing_prime=record.get('charged_prime_prefix'))


def cross(doc):
    for n, case in doc['cross'].items():
        for window, group in case['tables'].items():
            for label, table in group.items():
                for criterion, family, upper, item in cutoff_cases(table):
                    yield dict(evidence_class='CERTIFIED_FINITE', N=n, Q=table['Q'], window=window,
                               geometry=label, criterion=criterion, family=family,
                               z=item['largest_integer_z'], last_prime=item['last_positive_prime'],
                               count_lower=item['lower_count_at_last_positive'])


def render(doc):
    return {name: make(rows(doc)) for name, rows in
            [('error_zones.csv', zones), ('head_cutoffs.csv', heads), ('cross_shell.csv', cross)]}
