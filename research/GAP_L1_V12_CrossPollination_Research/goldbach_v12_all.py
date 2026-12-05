"""Run the unchanged V13 necessary-clock relaxations on the twelve predetermined V12 rows."""
import argparse
import json
from math import isqrt
from pathlib import Path
from goldbach_v12_cells import evaluate, load_native

MIDPOINTS = (2097153, 2097154, 111546646, 111546648)


def run(directory):
    native = load_native(directory / 'native_species_owner_quota.py')
    rows = []
    for M in MIDPOINTS:
        ell = isqrt(M - 1)
        for _ in range(3):
            ell = native.next_prime(ell)
            rows.append(evaluate(native, directory / 'native_species_owner_quota.json', M, ell))
    totals = {}
    for name in rows[0]['relaxations']:
        excess = [r['relaxations'][name]['row_prime_address_union'] - r['posthoc_selected_quota']
                  for r in rows]
        totals[name] = {'count_exact': excess.count(0),
                        'count_strictly_above': sum(e > 0 for e in excess),
                        'max_row_excess': max(excess), 'sum_excess': sum(excess),
                        'sum_row_bounds': sum(r['relaxations'][name]['row_prime_address_union'] for r in rows)}
    return {'row_schedule': 'Three successive prime owners above floor(sqrt(M-1)) for each of the four V12 midpoints.',
            'rows': rows, 'summaries': totals,
            'total_exact_selected_from_independent_posthoc_native_support_filter': sum(r['posthoc_selected_quota'] for r in rows)}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('v12_diagnostics', type=Path)
    args = p.parse_args()
    print(json.dumps(run(args.v12_diagnostics), indent=2))
