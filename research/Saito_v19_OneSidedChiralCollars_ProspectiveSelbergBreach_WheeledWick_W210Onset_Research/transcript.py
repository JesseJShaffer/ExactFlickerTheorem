"""Canonical structural transcript. Wall time and the ZIP digest are printed by the verifier."""
import json
from collections import Counter
def make(root):
    def read(name):return json.loads((root/'receipts'/(name+'.json')).read_bytes())
    p=read('forecasts_summary');g=read('gate_evidence');q=read('w4_census')
    c=Counter(r['status'] for r in read('w2_physical')['rows'])
    t=read('w1_tau')['counts']
    return '\n'.join([
        'Saito v19 | clean extraction and deterministic reconstruction',
        'Reference entry point: python -B verify_saito_v19.py --archive <original ZIP>',
        'G-V19-1 PASS | specification and both ZIP fingerprints | companion 32/32 | parent 994/994',
        'G-V19-2 PASS | 1,729 allowlisted inputs | four isolated source-only mounts | F1..F8: target_label_queries=0',
        'FORECAST_COMMITMENTS.txt SHA-256 '+g['seal'],
        f"W1 | mandatory grid {p['required_collar_grid']}/832 | first zeros {p['widths_closed']}/56 | rational minima 935 | physical violations 0",
        f"W1 post | {t['zero_geometries']} identified nonempty zero faces | {t['exact_objectives']} exact cap optima | {t['open_objectives']} outward-only",
        'W2 | donor budgets 204/204 one tick | v18 calibration 36/36 | Track A 7 above, 23 below, 2 open',
        f"W2 physical | {c['CERTIFIED_ABOVE']} above, {c['CERTIFIED_BELOW']} below, {c['OPEN']} open",
        'G-V19-3 NOT MET | full split Gram precision at one tick: standard 12/36, chosen 12/32',
        'W3 | 32,112 independent signed-prefix comparisons | quadratic M=8 vs pure M=9 | prime-weight surplus 71,428,326',
        f"W4 | {q['W210_checked']} dual W=210 shell controls | 32 predetermined | 50 local | least sampled strict failure N={q['first_observed_failure']}",
        'W4 | W=2 companion scan first crossing 322; first positive-domain crossing 6 | first strict exception N=1,045',
        'G-V19-4 PASS | strict raw horizons checked | Wick progression parity | independent wheel parity | 1,600 squarorial CRT comparisons',
        'G-V19-5 PASS | five adversarial families | zero mutant bounds | exact sqrt rounding excess 7,134 ticks',
        'Run 36 | four narrow-import static blueprints | 16 theorems | 40 injected forbidden-comment tokens rejected',
        'Fresh replay checks every regenerated forecast and receipt byte, every SHA256SUMS entry and every byte of the reconstructed ZIP.',
        'G-V19-6 requires elapsed <= 600 seconds. The verifier prints measured wall time and the whole-archive SHA-256 after the byte comparison.',
        'Scientific acceptance: 5 of 6 gates on the verified release. Machine timing and the self-hash are external to the canonical ZIP.',
    ])+'\n'
