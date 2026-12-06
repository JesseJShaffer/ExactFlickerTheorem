"""Deterministic v11 Goldbach lane replay from immutable inputs and new kernels."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import archive_reuse
import density
import polynomials
import thresholds
import tuple_bounds
from shared import compile_run,TAG

HERE=Path(__file__).resolve().parent
INPUTS=('input_mission.json','input_v10_receipt.json','input_w5_source.txt')

def benchmark():
    data=json.loads(compile_run('benchmark'))
    def enrich(node):
        if isinstance(node,dict):
            if 'bivariate_moments' in node:
                computed=archive_reuse.augment(node)
                assert node['nonadditive_numerators']==computed['nonadditive_numerators']
                node.update(computed)
            for value in node.values():enrich(value)
        elif isinstance(node,list):
            for value in node:enrich(value)
    enrich(data)
    gold=data['frames'][0];twins=data['frames'][2]
    assert gold['strict_unit_shadow']['OMC6'][5]==9719
    assert gold['strict_unit_shadow']['nonadditive_integer_lower'][1:]==[9684,9687]
    assert gold['shadow']['OMC6'][5]==9720
    assert gold['shadow']['nonadditive_integer_lower'][1:]==[9685,9688]
    assert twins['shadow']['OMC6'][5]==6424
    assert twins['shadow']['nonadditive_integer_lower'][1:]==[6369,6397]
    data['source_reconciliation']=dict(evidence_class='complete_census',
        W5_source_sha256=polynomials.W5_SHA,
        advertised_benchmark_carrier='strict bilateral head units with a>head',
        mission_requested_carrier='proper-square-onset shadow with head-prime seeds retained',
        source_benchmark_reproduced=True,seed_retained_benchmark=[9720,9685,9688],
        strict_unit_benchmark=[9719,9684,9687],
        discrepancy_reason='W5 excludes head-prime seeds; (7,1999993) contributes one witness and numerators 10,9,16',
        twin_source_upper_bound='a+2<2000000; the native lower-coordinate interval ends at 1999998',
        source_goldbach_diagonal='W5 permits a=E/2; the advertised E has even half, so its odd carrier has no diagonal',
        mission_goldbach_boundary='all new adjacent and archived frames preserve 3<=a<E/2')
    return data

def build():
    inputs={name:sha256((HERE/name).read_bytes()).hexdigest() for name in INPUTS}
    return dict(evidence_class=TAG,mission='v11-T3',
        polynomial_certificates=polynomials.certify(),
        marked_crt_thresholds=thresholds.derive(),
        archived_mixed_reuse=archive_reuse.derive(),
        new_benchmark=benchmark(),single_density=density.derive(),
        consecutive_tuples=tuple_bounds.derive(),
        provenance=dict(evidence_class=TAG,immutable_input_sha256=inputs,
            original_v10_census_reexecuted=False,original_W5_census_reexecuted=False,
            new_census_reason='the supplied two-million benchmark mixed moments were absent from the frozen v10 archive',
            new_threshold_method='three recentered quartic steps, dyadic snapping, one final exact sign pincer',
            inherited_zero_pnt_input='e=82302627/400000000000 from v9 Jordan-factor receipt',
            ledger_scope='exact source identities and finite census results; scalar density certificates; specified CRT main with open physical remainder'))

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    data=build()
    from checks import check_receipt
    check_receipt(data)
    text=json.dumps(data,sort_keys=True,indent=2)+'\n'
    if args.write:
        (HERE/'receipt.json').write_text(text)
        print('v11 Goldbach lane replayed and structurally verified; receipt.json written.')
    else:print(text,end='')

if __name__=='__main__':main()
