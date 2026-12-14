"""Validate all release members; rebuild forecasts with no post-census code or output staged."""
import ast
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT=Path(__file__).resolve().parent
ENV=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONOPTIMIZE='0',PYTHONHASHSEED='0',
         OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',SAITO_TAIL_WORKERS='4')
PRE=[('wick/predict.py',[],['wick/prospective.json']),
     ('hybrid_phys/predict.py',[],['hybrid_phys/prospective.json']),
     ('tail_norm/predict.py',['--write'],['tail_norm/prospective.json'])]
POST=[('wick/observe.py',[],['wick/receipt.json']),
      ('hybrid_phys/physical.py',[],['hybrid_phys/physical.json']),
      ('hybrid_phys/recovery_check.py',[],['hybrid_phys/integer_recovery_check.json']),
      ('hybrid_phys/full_receiver.py',['--write'],['hybrid_phys/full_receipt.json']),
      ('hybrid_phys/phantom.py',['--write'],['hybrid_phys/phantom.json']),
      ('crown2d/wing.py',[],['crown2d/w2a.json']),
      ('crown2d/chains.py',[],['crown2d/w2b.json']),
      ('crown2d/bivariate.py',[],['crown2d/w2c.json']),
      ('tail_norm/run.py',['--write'],['tail_norm/receipt.json']),
      ('weil_cond/run.py',['--write'],['weil_cond/receipt.json'])]
OUT=[]
def note(t):print(t,flush=True);OUT.append(t)
def digest(p):return sha256(p.read_bytes()).hexdigest()
def manifest():
    members=[p for p in ROOT.rglob('*')]
    assert not any(p.is_symlink() or p.name=='__pycache__' for p in members)
    ref={}
    for line in (ROOT/'SHA256SUMS.txt').read_text().splitlines():
        h,k=line.split('  ',1);assert k not in ref and re.fullmatch('[0-9a-f]{64}',h);ref[k]=h
    assert {str(p.relative_to(ROOT)):digest(p) for p in members if p.is_file() and p!=ROOT/'SHA256SUMS.txt'}==ref
    return ref

def static():
    idx=json.loads((ROOT/'HARNESS_REGISTRY.json').read_bytes())
    sources={str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.suffix in {'.py','.cpp','.h','.hpp','.cc','.c'}}
    assert set(idx['sources'])==sources
    optional={k for k in sources if k.startswith('discovery/')}
    assert optional==set(idx['optional_numerical_proposals'])
    for k in sources-optional:
        src=(ROOT/k).read_text();bad=['g'+'cd','l'+'cm','s'+'pf','flo'+'at','dou'+'ble']
        assert not re.search(r'\b(?:'+'|'.join(bad)+r')\b|\bmath\s*\.\s*(?:lo'+'g|sq'+'rt)'+r'\b',src),k
        assert not re.search(r'[-]DNDEBUG|#\s*define\s+NDEBUG',src),k
        if k.endswith('.py'):
            for node in ast.walk(ast.parse(src)):
                if isinstance(node,ast.Constant):assert type(node.value).__name__ not in ('flo'+'at','complex'),k
                if isinstance(node,ast.ImportFrom) and node.module=='math':
                    assert not any(x.name in bad+['lo'+'g','sq'+'rt','*']for x in node.names),k
    files=list((ROOT/'blueprints').glob('*.lean'));rh=list((ROOT/'RH/Research').glob('*.lean'))
    assert len(files)==4 and len(rh)==1
    for p in files+rh:
        src=p.read_text()
        assert 'theorem ' in src and len(src.splitlines())<150
        assert not re.search(r'^\s*import\s+Mathlib\s*$',src,re.M),p
        words=['so'+'rry','ad'+'mit','om'+'ega','de'+'cide','ax'+'iom','maxRec'+'Depth','maxHeart'+'beats']
        assert all(w.lower() not in src.lower() for w in words) and not any(c in src for c in ('ℝ','ℂ')),p
    return idx

def install(room,names):
    for name in names:
        p=room/name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/name,p)
def parsed(p):
    def pairs(t):
        result=dict(t);assert len(result)==len(t);return result
    def reject(v):raise ValueError('unexpected JSON numeric representation '+v)
    return json.loads(p.read_bytes(),object_pairs_hook=pairs,parse_float=reject,parse_constant=reject)
def stage(room,jobs,workers):
    def worker(job):
        name,args,expected=job
        cp=subprocess.run([sys.executable,'-B',str(room/name),*args],cwd=room,env=ENV,text=True,capture_output=True)
        if cp.returncode:raise ValueError(name+' '+cp.stdout+cp.stderr)
        for o in expected:
            assert (room/o).read_bytes()==(ROOT/o).read_bytes(),o
            if o.endswith('.json'):assert parsed(room/o)['evidence_class']=='CERTIFIED_FINITE',o
    with ThreadPoolExecutor(max_workers=workers) as pool:list(pool.map(worker,jobs))


def main():
    assert not sys.flags.optimize
    files=manifest();reg=static()
    with ZipFile(ROOT/'mission/Saito_v14_Companion_Resources_Bundle.zip') as z:
        assert z.testzip() is None
        m=z.read('COMPANION_MANIFEST.txt');assert m==(ROOT/'mission/COMPANION_MANIFEST.txt').read_bytes()
        source={ln.split('  ',1)[1]:ln.split('  ',1)[0] for ln in m.decode().splitlines()}
        assert len(source)==43 and set(z.namelist())==set(source)|{'COMPANION_MANIFEST.txt'}
        assert all(sha256(z.read(n)).hexdigest()==v for n,v in source.items())
    note('HYGIENE PASS | All registered discrete cores passed source scans; five narrow promotion blueprints passed static hygiene.')
    with TemporaryDirectory(prefix='saito14-stage-') as d:
        room=Path(d)
        pre={'wick/arithmetic.py','wick/shell_source.py','wick/model.py','wick/predict.py',
             'hybrid_phys/model.py','hybrid_phys/algebra.py','hybrid_phys/logs.py','hybrid_phys/verify_case.py','hybrid_phys/predict.py',
             'tail_norm/scenario.py','tail_norm/prices.py','tail_norm/geometry.cpp','tail_norm/species.hpp','tail_norm/predict.py','tail_norm/fits.py'}
        pre.update(s for s in files if s.startswith('hybrid_phys/witnesses/'))
        install(room,pre)
        assert all(not (room/k).exists() for k in ('wick/observe.py','hybrid_phys/physical.py','tail_norm/physical.cpp','tail_norm/run.py'))
        stage(room,PRE,3)
        commits={outs[0]:digest(room/outs[0]) for name,args,outs in PRE}
        assert {line.split('  ')[1]:line.split('  ')[0] for line in (ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines()}==commits
        for p in commits:assert parsed(room/p)['target_label_queries']==0
        install(room,['hybrid_phys/source_caps.py','hybrid_phys/theta_identity.py','hybrid_phys/integer_recovery.py'])
        stage(room,[('hybrid_phys/source_caps.py',[],['hybrid_phys/source_caps.json']),('hybrid_phys/theta_identity.py',['--write'],['hybrid_phys/theta_identity.json']),('hybrid_phys/integer_recovery.py',[],['hybrid_phys/integer_recovery.json'])],3)
        note('G-V14-1 PASS | Three target-free forecasts reproduced with post-census code and comparison receipts withheld.')
        lanes={'wick','crown2d','hybrid_phys','tail_norm','weil_cond'}
        inputs=[s for s in files if s.split('/')[0] in lanes and (s.endswith(('.py','.cpp','.hpp','.txt')) or s in ('hybrid_phys/full_witnesses.json','hybrid_phys/legacy/phantom_bases.json'))]
        install(room,inputs);stage(room,POST,5)
        stage(room,[('hybrid_phys/tables.py',[],['hybrid_phys/thresholds.csv','hybrid_phys/physical_bands.csv'])],1)
        assert all(digest(room/k)==v for k,v in commits.items())
        w=parsed(room/'wick/prospective.json');o=parsed(room/'wick/receipt.json')
        assert len(w['rows'])==84 and len(o['direct_rank'])==18 and o['forecast_sha256']==commits['wick/prospective.json']
        assert o['physical_prime_counts'][-1]==[32768,3115]
        note('G-V14-2 VERIFIED | Raw, Wick and physical rank identities agree. The deterministic squared-error hypothesis has physical counterexamples.')
        a=parsed(room/'crown2d/w2a.json')['rows'];b=parsed(room/'crown2d/w2b.json')['rows'];c=parsed(room/'crown2d/w2c.json')['rows']
        assert len(a)==21 and len(b)==385 and len(c)==3
        assert all(h['core_cardinality']==2*h['M']*h['N']+h['M']*(h['M']-1) for h in b)
        note('G-V14-3 VERIFIED | Supported wing sieves, signed multi-shell deductions and rational bivariate finite-lattice certificates reproduced.')
        h=parsed(room/'hybrid_phys/prospective.json')['rows'];p=parsed(room/'hybrid_phys/physical.json')['rows']
        assert len(h)==96 and len(p)==11 and all(v['lower_count_uniform']>0 for v in p)
        sup=parsed(room/'hybrid_phys/source_caps.json')['rows']
        for measured,source in zip(p,sup,strict=True):
            assert measured['N']==source['N'] and measured['lower_count_uniform']==source['uniform_lower'] and measured['lower_count_using_individual_theta_caps']==source['separate_band_lower']
            assert measured['actual_Ctheta'][0]<=source['Ctheta_ticks'][1] and source['Ctheta_ticks'][0]<=measured['actual_Ctheta'][1]
        assert sum('Cstar_ticks' in v for v in h)==54
        for v in h:
            if 'Cstar_ticks' in v:assert 0<=v['Cstar_ticks'][1]-v['Cstar_ticks'][0]<=1
            else:assert v['Cstar']=='infinity' and v['farkas_budget_gap_floor_ticks']>0
        note('G-V14-4 VERIFIED | All 96 null-target LP cases certified; eleven physical folded-band checks, full-receiver controls and 127 integer recovery comparisons reproduced.')
        t=parsed(room/'tail_norm/receipt.json');assert len(t['bilateral'])==25 and t['commitment_sha256']==commits['tail_norm/prospective.json']
        assert len(t['normalized']['source_tail_trained'])==36
        note('G-V14-5 VERIFIED | All thirty source predictions, twenty-five OMC6 controls, normalized prices, and independent maximin dual checks reproduced.')
        q=parsed(room/'weil_cond/receipt.json');assert len(q['rows'])==5
        v=q['rows'][-1];assert v['shell']==[1451**2,1451**3]
        cells=[(row['D'],x['c'])for row in q['rows']for x in row['real_pair_tests'] if x['minimum'][1]<0]
        assert cells==[(1451,'1/2')] and sum(x['minimum'][0]>0 for row in q['rows']for x in row['real_pair_tests'])==19
        note('G-V14-6 STRESS TEST REPRODUCED | 19/20 charged forms positive; all-twenty positivity falsified at D=1451, c=1/2 by verified negative inertia and an integer vector.')
    assert all((ROOT/s).is_file() for s in ('SAITO_V14_REPORT.md','SOURCE_AND_CLAIM_LEDGER.md'))
    assert files==manifest()
    note(f'G-V14-7 PASS | {len(files)}/{len(files)} manifested files matched before and after regeneration. Every staged result matched byte for byte.')
    assert (ROOT/'Saito_v14_CLEAN_REPLAY.txt').read_text().splitlines()==OUT
if __name__=='__main__':main()
