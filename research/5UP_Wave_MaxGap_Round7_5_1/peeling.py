"""Prospective structural peeling; no prime label or composite credit assigned."""
from pathlib import Path
import sys
from collections import deque

sys.path.insert(0, str(Path(__file__).resolve().parent / 'inputs/Borma_Round7_5_Toolkit/tools'))
from eft_coset_bisection_mur_tools import StageBankGenerator, FlickerWaveCarrier, QuadraticStripBlockEngine


def queue_core(S, p, q):
    """Independent degree-queue multigraph; physical edges, no dedup of parallel edges."""
    incidence = {}
    work = {'edge_endpoint_insertions': 0, 'queue_pops': 0, 'incidence_visits': 0, 'edge_removals': 0}
    for x in S:
        for k in ((0, x % p), (1, x % q)):
            incidence.setdefault(k, set()).add(x)
            work['edge_endpoint_insertions'] += 1
    pending = deque(sorted(k for k, v in incidence.items() if len(v) <= 1))
    remaining = set(S)
    while pending:
        k = pending.popleft()
        work['queue_pops'] += 1
        for x in sorted(incidence[k]):
            work['incidence_visits'] += 1
            assert len(incidence[k]) <= 1
            assert x in remaining
            remaining.remove(x)
            work['edge_removals'] += 1
            for v in ((0, x % p), (1, x % q)):
                incidence[v].remove(x)
                if len(incidence[v]) == 1:
                    pending.append(v)
    assert all(len(v) != 1 for v in incidence.values())
    return sorted(remaining), work


def helper_meter(S, p, q):
    """Count actual scan work of supplied repeated-scan helper independently."""
    work = {'rounds': 0, 'degree_endpoint_updates': 0, 'drop_predicate_tests': 0}
    remaining = set(S)
    while True:
        work['rounds'] += 1
        a, b = {}, {}
        for x in remaining:
            a[x % p] = a.get(x % p, 0) + 1
            b[x % q] = b.get(x % q, 0) + 1
            work['degree_endpoint_updates'] += 2
        drop = {x for x in remaining if a[x % p] <= 1 or b[x % q] <= 1}
        work['drop_predicate_tests'] += len(remaining)
        if not drop:
            break
        remaining.difference_update(drop)
    return sorted(remaining), work


def run():
    out = []
    # Only source bank needed to construct head carrier, not target classifications.
    bank = StageBankGenerator(4001)
    for N in (100000, 1000000):
        c = FlickerWaveCarrier(510510, 210).centered_pronic_carrier(N, bank)
        S = [f.x for f in c['tuples']]
        pairs = ((13, 17, 19, 23), (13, 17, 97, 101), (13, 17, 127, 131))
        rows = []
        for p1, q1, p2, q2 in pairs:
            helper = QuadraticStripBlockEngine.peel_residual_two_pass(S, p1, q1, p2, q2)
            a, work1 = queue_core(S, p1, q1)
            b, work2 = queue_core(a, p2, q2)
            a0, scans1 = helper_meter(S, p1, q1)
            b0, scans2 = helper_meter(a0, p2, q2)
            assert a == a0 and b == b0 == helper['residual_2core_final']
            assert len(a) == helper['pass1_residual_2core'] and len(b) == helper['pass2_residual_2core']
            assert len(S) == len(S)-len(a) + len(a)-len(b) + len(b)
            rows.append({'pairs': [[p1,q1],[p2,q2]], 'res1':len(a), 'res2':len(b), 'pass1_peeled':len(S)-len(a), 'pass2_peeled':len(a)-len(b), 'queue_work':[work1,work2], 'helper_scan_work':[scans1,scans2], 'residual_addresses':b})
        out.append({'N':N,'R':len(S),'L':c['L'],'U':c['U'],'z':c['z'],'carrier_addresses':S,'rows':rows})
    witness = QuadraticStripBlockEngine.verify_curved_band_p38_pf01(1000000,4003,4051,61667)
    assert witness['cross_band_triprime_witness']
    return {'centered':out,'PF01_helper':witness,'carrier_bank_limit':bank.limit,'carrier_bank_mark_steps':bank.mark_steps,'carrier_bank_extensions':bank.extensions,'target_label_queries':0,'peeling_prime_credit':0}

if __name__ == '__main__':
    import json
    print(json.dumps(run(), sort_keys=True))
