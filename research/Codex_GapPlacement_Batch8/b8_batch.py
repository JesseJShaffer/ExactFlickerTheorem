"""Run topics in custody order or consolidate their independently audited rows."""
import argparse
import csv
from fractions import Fraction
from hashlib import file_digest
import json
import os
import subprocess
import sys
from time import perf_counter

from b8_common import ROOT, unpack, write_unified_summary

TOPICS=(1,2,3)


def audited(topic):
    name=f'b8_t{topic}'
    p=ROOT/f'{name}_prospective.json'
    a=json.loads((ROOT/f'{name}_audit.json').read_bytes())
    with p.open('rb') as f:
        assert file_digest(f,'sha256').hexdigest()==a['prospective_sha256']
    assert a['byte_identical'] and not a['soundness_violations']
    first=json.loads((ROOT/f'{name}_run.json').read_bytes())
    assert first['prospective_sha256']==a['prospective_sha256']
    assert max(first['peak_rss_kib'],a['peak_rss_kib'])<2*(1<<20)
    return json.loads(p.read_bytes())['result']


def reductions(t1,t2,t3):
    for b in t1['bands']:
        for r in b['shells']:
            bounded=0
            for x in r['cofactor_bands']:
                K=x['K']
                # Each odd cofactor occurs at most once per odd multiple in
                # the shell, and a semiprime quotient fixes its p,q pair.
                maximum=-(-r['shell']//K)
                guaranteed=max(0,x['N_dense']-(x['odd_count']-x['pi_interval_floor'])*maximum)
                assert guaranteed<=x['P_dense']
                bounded+=guaranteed
                yield {'experiment':'B8-T1-analytic-cap','topic':1,'S':b['S'],'shell':r['shell'],
                       'K':K,'odd_multiplicity_cap':maximum,'RS_only_certified_dense_term':guaranteed}
            yield {'experiment':'B8-T1-analytic-cap-shell','topic':1,'S':b['S'],'shell':r['shell'],
                   'RS_only_certified_dense_term':bounded}
    for rec in t2['factorial_frames']:
        for group in rec.get('fixed_species',[]):
            for cell in group['phase_cells']:
                if cell['stride']!=420:continue
                data=unpack(cell['summed_count_arithmetic'])
                # Mod-12 is one complete partition of the conductors.
                # These counts retain species increments before the sum over phases.
                v=data[:12].sum(axis=0)
                row={'experiment':'B8-T2-fixed-species-energy','topic':2,'N':rec['N'],'E0':cell['first_target'],
                     'J':cell['J'],'stride':cell['stride'],'family':cell['family'],'coupling':cell['coupling'],
                     'linear_hits':int(v[6]),'square_hits':int(v[7]),'composite_cofactor_hits':int(v[8])}
                for c,key in enumerate(('linear_energy','square_increment','early_increment'),3):
                    den=t2['fixed_count_scale']*cell['J']
                    row[key+'_lo']=str(Fraction(int(v[c]),den))
                    row[key+'_hi']=str(Fraction(int(v[c])+int(v[0])*(1 if c==3 else 2),den))
                yield row
    for r in t3['windows']:
        W=r['OMC'][5]
        v=r['floors']
        yield {'experiment':'B8-T3-floor-summary','topic':3,'kind':r['kind'],'X':r['X'],'L':r['L'],
               'W':W,'floor_ratio':str(Fraction(v['dense_sparse_with_CC'],W)),
               'dense_floor_ratio':str(Fraction(v['dense_with_CC'],W)),
               'without_CC_floor':v['bilateral_single_arm_union']}


def main():
    p=argparse.ArgumentParser()
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument('--execute',action='store_true')
    mode.add_argument('--summarize',action='store_true')
    mode.add_argument('--prospective-only',action='store_true')
    mode.add_argument('--audit',action='store_true')
    opt=p.parse_args()
    start=perf_counter()
    modes=[]
    if opt.execute or opt.prospective_only:
        modes.append('--prospective-only')
    if opt.execute or opt.audit:
        modes.append('--audit')
    for flag in modes:
        for name in [*(f'b8_t{k}.py' for k in TOPICS),'b8_t2_stride420.py']:
            subprocess.run([sys.executable,'-B',name,flag],cwd=ROOT,check=True,
                           env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'))
    if opt.prospective_only:
        return
    extra=list(reductions(*(audited(topic) for topic in TOPICS)))
    exact=audited('2_stride420')
    assert len(exact['cells'])==210
    with (ROOT/'b8_t2_stride420_summary.csv').open(newline='') as stream:
        extra.extend({**r,'topic':2,'experiment':r['experiment']+'-exact-grid'} for r in csv.DictReader(stream))
    write_unified_summary([{**r,'soundness_violations':0} for r in extra])
    if opt.execute:
        elapsed=perf_counter()-start
        print(f'Combined elapsed {elapsed:.3f}s')
        assert elapsed<=600


if __name__=='__main__':
    main()
