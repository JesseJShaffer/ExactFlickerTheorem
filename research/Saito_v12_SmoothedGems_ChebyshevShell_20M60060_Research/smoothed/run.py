"""Build exact W1/W2 receipts, including universal support-LP dual certificates."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
from math import prod
from pathlib import Path
import json
import moments,support,upper
from windows import FACES,primes_to,fracstr,window,progression

HERE=Path(__file__).resolve().parent

def structural_tests():
    # Verify both support constructions at every abstract subset for representative
    # levels. Include phases having no physical counterpart inside this small shell.
    for z,Q in ((17,40),(23,100)):
        ps=primes_to(z);groups=support.increments(z,Q); weights={k:{1:v} for k,v in [('Rosser',1),*((f,cc[0]) for f,cc in FACES.items())]}
        for p,added in groups:
            for label,values in added.items():weights[label].update(values)
        for subset in range(1,1<<len(ps)):
            value=prod(p for i,p in enumerate(ps) if subset>>i&1)
            assert all(sum(c for d,c in face.items() if value%d==0)<=0 for face in weights.values())
        assert all(max(w)<=Q for w in weights.values())
    # All residues, every D on a deliberately short carrier, both ramp junctions.
    for name in ('W0','W1','W2','FT1:1/3','FT2:1/4'):
        bs,w=window(21,name)
        for d in range(1,43):
            for phase in range(d):
                i=1+(phase-1)%d;assert progression(bs,d,phase)==sum(w[i::d])

def check(data):
    assert data['evidence_class']=='CERTIFIED_FINITE'
    a=data['moments'];b=data['support'];r=a['physical_cases']['250']
    assert F(73,1000)<F(r['W0']['faces']['G3']['canonical_main_over_unit'])<F(74,1000)
    assert F(r['W0']['faces']['G3']['small_L1_over_main'])>F(94,100)
    assert F(26,100)<F(r['W1']['faces']['G3']['small_L1_over_main'])<F(27,100)
    assert a['choices']['250/G3']['FT1']['minimum_small_subject_to_signed']=='FT1:1/3'
    assert a['choices']['250/G3']['FT2']['minimum_small_subject_to_signed']=='FT2:1/4'
    assert all(c['evidence_class']=='CERTIFIED_FINITE' and c['checked_progressions']==2*int(n)
               for n,rows in a['physical_cases'].items() for c in rows.values())
    assert len(b['supported_cutoff_results'])==96
    for key,models in b['supported_cutoff_results'].items():
        for family,variants in models.items():
            for kind,row in variants.items():
                assert F(row['main'])-F(row['budget'])==F(row['margin'])
                assert row['large_D_error']==0 and abs(F(row['actual_signed_error']))<=F(row['actual_L1'])<=F(row['budget'])
                if row['positive']:assert row['positive_prime_prefixes'][-1]==row['last_prime']
    assert b['joint_200_law']=={'evidence_class':'CERTIFIED_FINITE','positive_atoms':700,'smallest_atom':'1/102192090','empty_mass':'0','unit_mass':'1', 'exact_visible_marginals':101}
    assert upper.test_all_marginals(b['universal_upper_certificates']['100/1_1'],200)>100
    for key,z in ((100,97),(250,191),(500,307),(1000,541),(2000,937),(5000,1973)):
        assert b['universal_upper_certificates'][f'{key}/1_1']['cutoff']==z
    assert a['physical_cases']['10000']['W1']['checked_progressions']==20000
    assert F(a['physical_cases']['1000']['FT1:1/3']['dual']['G3']['root_scale']['signed_square_over_sum_term_squares'])>4
    assert len(b['final_unrestricted_head_frontiers'])==96
    assert b['final_unrestricted_head_frontiers']['100/1_1/W1/exact_EM']['exact_optimal_integer_z']==60
    for p in b['full_LP_at_sampled_heads'].values():assert p['patterns']==2**len(p['head'])-1
    return True

def negatives(d):
    for key,old,bad in [(d,'evidence_class','CONJECTURAL'),(d['moments']['choices']['250/G3']['FT1'],'minimum_small_subject_to_signed','FT1:1/4'),(d['support']['universal_upper_certificates']['100/1_1'],'cube_shift','0')]:
        good=key[old];key[old]=bad
        try:check(d)
        except AssertionError:pass
        else:raise RuntimeError('corrupted record passed')
        key[old]=good

def main():
    par=ArgumentParser();par.add_argument('--write',action='store_true');par.add_argument('--check',action='store_true');args=par.parse_args()
    file=HERE/'receipt.json'
    if args.check:
        data=json.loads(file.read_bytes());check(data);negatives(data);return
    structural_tests()
    result={'evidence_class':'CERTIFIED_FINITE','moments':moments.run(),'support':support.run(),
        'verdicts':{'exact_finite_difference':'KEEP','pointwise_support_minors':'KEEP',
        'uniform_smoothing_dominance':'REJECT','single_global_ramp':'REJECT','D_above_shell_width':'NARROW',
        'uniform_bilinear_remainder':'NARROW','LMT-GUARD-16':'NARROW'}}
    check(result);negatives(result)
    raw=json.dumps(result,sort_keys=True,separators=(',',':'))+'\n'
    if args.write:file.write_text(raw)
    else:assert file.read_text()==raw
    print('W1/W2 progression, high-product transpose, support-minor and optimality certificates verified.')

if __name__=='__main__':main()
