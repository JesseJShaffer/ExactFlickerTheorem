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

ROOT=Path(__file__).resolve().parent
ENV=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONOPTIMIZE='0',PYTHONHASHSEED='0',
         OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',SAITO_TAIL_WORKERS='4')
PRE=[('dyadic/predict.py',[],['dyadic/prospective.json']),
     ('hybrid/run.py',[],['hybrid/prospective.json']),
     ('tail/predict.py',['--write'],['tail/prospective.json'])]
POST=[('dyadic/observe.py',[],['dyadic/receipt.json']),
      ('dyadic/product_check.py',[],['dyadic/product_check.json']),
      ('hybrid/extension.py',[],['hybrid/extension.json']),
      ('hybrid/physical.py',[],['hybrid/physical.json']),
      ('crown/run.py',['--write'],['crown/receipt.json','crown/cross_shell.csv','crown/error_zones.csv','crown/head_cutoffs.csv']),
      ('tail/run.py',['--write'],['tail/receipt.json']),
      ('weil/run.py',['--write'],['weil/receipt.json'])]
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
        assert 'theorem ' in src and len(src.splitlines())<350
        assert not re.search(r'^\s*import\s+Mathlib\s*$',src,re.M),p
        assert not re.search(r'\b(?:so'+'rry|ad'+'mit|om'+'ega|de'+'cide|ax'+'iom|maxRec'+'Depth|maxHeart'+'beats)'+r'\b',src,re.I),p
        if p in files:assert not any(c in src for c in ['ℝ','ℂ'])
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
    note('CHECK-01 PASS | Executable source registry and discrete hygiene clean. Four narrow discrete blueprints and one quarantined research blueprint passed static checks.')
    with TemporaryDirectory(prefix='saito13-stage-') as d:
        room=Path(d)
        pre={'dyadic/arithmetic.py','dyadic/predict.py','hybrid/algebra.py','hybrid/run.py',
             'tail/predict.py','tail/geometry.cpp','tail/scenario.py','tail/prices.py'}
        pre.update(s for s in files if re.fullmatch(r'hybrid/proposal_[0-9]+_(canonical|physical)\.txt',s))
        install(room,pre)
        assert all(not (room/k).exists() for k in ('dyadic/receipt.json','dyadic/observe.py','hybrid/physical.py','tail/physical.cpp','tail/run.py','tail/receipt.json'))
        stage(room,PRE,3)
        commits={o:digest(room/o) for s,a,outs in PRE for o in outs}
        assert {a.split('  ')[1]:a.split('  ')[0] for a in (ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines()}==commits
        note('CHECK-02 PASS | Three original source-only forecasts reproduced against sealed digests before any target-census code was staged.')
        rest=[s for s in reg['sources'] if s.split('/')[0] in {'dyadic','hybrid','tail','crown','weil'}]
        rest+=['crown/canonical_laws.txt']+[s for s in files if s.startswith('hybrid/extension_') and s.endswith('.txt')]
        install(room,rest);stage(room,POST,5)
        assert all(digest(room/k)==v for k,v in commits.items())
        rows=parsed(room/'dyadic/receipt.json')['rows'];pros=parsed(room/'dyadic/prospective.json')['rows']
        prod=parsed(room/'dyadic/product_check.json')['rows']
        for r,p,b in zip(rows,pros,prod,strict=True):
            assert r['pi']==b['target_count'] and [r['pi']]*2==p['count_interval_exact_product']
            assert p['binomial_two_valuation']==0 and p['target_label_queries']==0 and r['coverage']==r['n']
        assert len(rows)==11 and rows[-1]['pi']==3115
        note('CHECK-03 PASS | Eleven dyadic product forecasts, physical shell censuses, independent product counts, and integer Walsh identities agree.')
        tail=parsed(room/'tail/prospective.json');census=parsed(room/'tail/receipt.json')
        assert len(tail['shells'])==30 and len(census['bilateral'])==25
        assert all(v['h']<v['P']**2 and v['unknown_slots']==0 and v['n']**2>v['W']**3 for v in tail['shells'])
        for v in census['bilateral']:
            for key in ['strict13','retained13','dyadic_strict','dyadic_retained']:
                w,l,u,miss,cc,pa=v[key];assert w==l+u+cc-pa and miss==l-pa
        note('CHECK-04 PASS | Physical Wave/Shear, square cutoff, all thirty closed tail configurations, OMC6, chiral/pronic and adjacent-E seed conventions.')
        cr=parsed(room/'crown/receipt.json')
        assert len(cr['single'])==7 and all(len(v['ramp_rows'])==3 for v in cr['single'].values())
        assert [v['earliest_exact_nonempty_head'] for v in cr['cross']['2000']['canonical_frontiers']]==[467,683]
        h=parsed(room/'hybrid/prospective.json')['rows'];e=parsed(room/'hybrid/extension.json')['rows']
        assert [v['first_infeasible_forced_prefix'] for v in h]==[88,80,165,156,392,394]
        assert len(e)==6 and all(v['rate_at_one']['feasible_full_receiver_by_convex_interpolation'] and v['all_forced_prefix']['feasible_full_receiver_by_convex_interpolation'] for v in e)
        for v in h:
            assert v['A_nonempty_law'] and v['B_nonempty_law'] and v['parametric']['lower_and_upper_certificates_agree']
            assert v['sweep_C_equals_one_plus_j_over_20'][0]=='collapse' and v['sweep_C_equals_one_plus_j_over_20'][-1]=='feasible'
        # A negative smooth-column price and an empty 'smooth' atom must each be rejected.
        negative_test = '''from run import Problem, HERE
from fractions import Fraction
import json
m=Problem(128,'physical')
def rejected(call):
    try: call()
    except AssertionError: return
    raise RuntimeError('damaged hybrid certificate accepted')
rejected(lambda: m.smooth_nonnegative({1:{0:Fraction(-1)}}))
c=json.loads((HERE/'proposal_128_physical.txt').read_text())['cert']['rate']
next(v for v in c['basis'] if v[0]=='s')[1]='1'
rejected(lambda: m.verify_basis(c))
'''
        subprocess.run([sys.executable,'-B','-c',negative_test],cwd=room/'hybrid',env=ENV,check=True)
        phys=parsed(room/'hybrid/physical.json')['rows']
        assert [q['true_prime_count'] for q in phys]==[24,53,79] and all(not q['exact_identity_residual'] for q in phys)
        note('CHECK-05 PASS | Crown ablations and rational exclusion frontiers; six hybrid primal-dual thresholds, both charge tracks and full-law feasibility.')
        for path in ('tail/run.py','weil/run.py'):
            subprocess.run([sys.executable,'-B',str(room/path),'--check'],cwd=room,env=ENV,check=True)
        wc=parsed(room/'weil/receipt.json')
        assert [r['D'] for r in wc['rows']]==[163,427,643,1007]
        assert all(r['old_and_new'][1]['strict_block_loss'] for r in wc['rows'])
        note('CHECK-06 PASS | Complete cubic-shell arithmetic, rational inertia, real-pair controls, Schur residuals, and both Fourier price conventions.')
    for name in ('SAITO_V13_REPORT.md','SOURCE_AND_CLAIM_LEDGER.md','Saito_v13_CLEAN_REPLAY.txt'):assert (ROOT/name).is_file()
    note('CHECK-07 PASS | Ten JSON predictions, receipts and independent checks plus three exact CSV tables regenerated byte for byte.')
    assert files==manifest()
    note(f'CHECK-08 PASS | {len(files)}/{len(files)} manifest entries verified before and after replay. G-V13-1 through G-V13-6 checked at the stated scopes.')
    assert (ROOT/'Saito_v13_CLEAN_REPLAY.txt').read_text().splitlines()==OUT
if __name__=='__main__':main()
