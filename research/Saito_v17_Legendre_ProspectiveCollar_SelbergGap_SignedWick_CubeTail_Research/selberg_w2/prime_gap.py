"""Compare like-normalized, support-only, post-designed endpoints using integer arithmetic."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def rows(name):
    return json.loads((ROOT / 'receipts' / f'selberg_{name}.json').read_bytes())['rows']


def run():
    lower = {}
    upper = {}
    for group, field in [('majorants', 'B_safe_over_H_lower_ticks_2^-66'), ('sharp_bounds', 'lower_tick66')]:
        for record in rows(group):
            key = record['N'], record['base']
            candidate = int(record[field]), record['collar'], group
            lower[key] = max(lower.get(key, candidate), candidate)
    for record in rows('nested_bounds'):
        key = record['N'], record['base']
        candidate = int(record['B_optimum_over_H_ticks_2^-66'][0]), record['collar'], 'nested_bounds'
        lower[key] = max(lower[key], candidate)
    for group in ('joint', 'joint_adaptive'):
        for record in rows(group):
            key = record['N'], record['base']
            candidates = [(int(record['joint_cost_over_H_ticks_2^-66'][1]), f'{group}/joint'),
                          (int(record['slice_cost_over_H_upper_ticks_2^-66']), 'slice'),
                          (int(record['global_resource_only_over_H_upper_ticks_2^-66']), 'global')]
            upper[key] = min(upper.get(key, min(candidates)), min(candidates))
    assert len(lower) == 36 and lower.keys() == upper.keys()
    out = []
    for (n, b), (budget, collar, source) in sorted(lower.items()):
        cap, cap_source = upper[n, b]
        out.append(dict(N=n, base=b, selected_collar=collar, budget_source=source, cap_source=cap_source,
                        budget_lower_tick66=str(budget), mixed_upper_tick66=str(cap),
                        certified_margin_lower_tick66=str(budget-cap)))
    summary = dict(evidence_class='CERTIFIED_FINITE', design='post-seal standard selectors, support-only pricing',
                   positive_lower_margins=sum(int(row['certified_margin_lower_tick66']) > 0 for row in out), rows=out)
    (ROOT/'receipts/selberg_prime_gap.json').write_text(json.dumps(summary, sort_keys=True, separators=(',', ':'))+'\n')


if __name__ == '__main__':
    run()
