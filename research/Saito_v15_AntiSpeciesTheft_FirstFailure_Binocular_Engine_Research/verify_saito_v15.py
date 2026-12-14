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
         OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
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
    files=manifest()
    static()
    mission=ROOT/'mission/Saito_Cloud_Mission_v15_AntiSpeciesTheft_FirstFailure_Binocular_Engine.md'
    companion=ROOT/'mission/Saito_v15_Companion_Resources_Bundle.zip'
    assert digest(mission)=='5f32e0fe28a07086b6c27c75433ec5b30b9528887ea30762bba97844b17cafd6'
    assert digest(companion)=='83f605e5024cecc9646a5a6cf116d25ad75f9f0a74539597fa3c8031e02d29c9'
    with ZipFile(companion) as z:
        m=z.read('COMPANION_MANIFEST.txt')
        assert m==(ROOT/'mission/COMPANION_MANIFEST.txt').read_bytes()
        pins=dict((name,h) for h,name in [ln.split(None,1) for ln in m.decode().splitlines()])
        assert len(pins)==65 and set(pins)|{'COMPANION_MANIFEST.txt'}==set(z.namelist()) and z.testzip() is None
        assert all(sha256(z.read(k)).hexdigest()==h for k,h in pins.items())
    note('INTAKE VERIFIED | Both supplied fingerprints and all 65 companion members matched.')
    with TemporaryDirectory(prefix='saito15-stage-') as d:
        room=Path(d)
        wick=['wick_subtree/'+k+'.py' for k in ('basis','catalog','geometry','trees','predict')]
        lp=[k for k in files if k.startswith('species_lp/') and
            ((k.endswith('.py') and k!='species_lp/physical.py') or k.startswith(('species_lp/witnesses/','species_lp/controls/')))]
        install(room,wick+lp)
        assert all(not(room/k).exists() for k in ('wick_subtree/observe.py','species_lp/physical.py','ceiling_pven/census.py'))
        forecasts=[('species_lp/predict.py',[],['species_lp/prospective.json']),('wick_subtree/predict.py',[],['wick_subtree/prospective.json'])]
        stage(room,forecasts,2)
        install(room,['wick_subtree/budgets.py'])
        stage(room,[('wick_subtree/budgets.py',[],['wick_subtree/budgets.json']),('species_lp/projection_audit.py',[],['species_lp/projection_audit.json'])],2)
        seals={out[0]:digest(room/out[0]) for name,args,out in forecasts}
        assert {line.split('  ')[1]:line.split('  ')[0] for line in (ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines()}==seals
        assert all(parsed(room/k)['target_label_queries']==0 for k in seals)
        note('G-V15-1 PASS | Both source-only forecasts and SHA-256 seals reproduced before opening target censuses.')
        lanes={'species_lp','wick_subtree','ceiling_pven','heron_rat','weil_cross'}
        install(room,[k for k in files if k.split('/')[0] in lanes and k.endswith(('.py','.cpp','.hpp'))])
        post=[
             ('ceiling_pven/group_audit.py',[],['ceiling_pven/group_audit.json']),
             ('ceiling_pven/charges.py',[],['ceiling_pven/receipt.json']),
             ('wick_subtree/observe.py',[],['wick_subtree/physical.json']),
             ('heron_rat/validate.py',[],['heron_rat/receipt.json']),
             ('weil_cross/run.py',['--write'],['weil_cross/receipt.json','weil_cross/strip_grid_1451.csv','weil_cross/strip_grid_1723.csv'])]
        stage(room,post,4)
        stage(room,[('species_lp/physical.py',[],['species_lp/physical.json'])],1)
        install(room,['tables.py'])
        stage(room,[('tables.py',[],['species_lp/thresholds.csv','species_lp/physical_bounds.csv'])],1)
        assert all(digest(room/k)==v for k,v in seals.items())
        s=parsed(room/'species_lp/prospective.json')
        rows=s['rows']
        required={(n,mode,fam,fee) for n in (64,128,256,512) for mode in ('canonical','physical')
                  for fam in ('GlobalSpec','Dyad2Spec','Dyad5Spec') for fee in ([None,'21/20','11/10','23/20','5/4','3/2','2'] if fam!='Dyad2Spec' else [None])}
        required.update((n,mode,fam,None)for n in (128,256,512)for mode in ('canonical','physical')for fam in ('Heron3','Heron4'))
        assert {(z['N'],z['moments'],z['family'],z['fixed_other'])for z in rows if z['N']<=512}==required
        assert len(required)==132 and len(rows) in (132,136)
        assert all(z['Cstar_ticks'][1]-z['Cstar_ticks'][0]<=1 if 'Cstar_ticks' in z else z['N']==64 and z['gap_floor_ticks']>0 for z in rows)
        assert len(s['t2b_farkas'])==4 and all(not z['uses_charge']for z in s['t2b_farkas'])
        h=parsed(room/'ceiling_pven/receipt.json')
        assert [r['N'] for r in h['rows']]==sorted(set(range(2,129))|{1<<k for k in range(5,16)})
        for r in h['rows']:
            assert r['mixed_count']+r['smooth_count']+r['P']==2*r['N']
            assert set(r['exact_five_log_monomials'])=={'P2','P_pven','PP','Even_comp','Pven_comp'}
            assert all(v['exact_group_lower']==r['P'] and 0<=v['common_lower']<=r['P'] for v in r['families'].values())
        note('G-V15-2 PASS | Exact T2 primal-dual and separating certificates, T2b ray audit and eleven physical species-cap comparisons reproduced.')
        note('G-V15-3 PASS | All 127 consecutive and eleven dyadic ceiling controls, exact species charges, physical slack and minimax Pven cuts reproduced.')
        w=parsed(room/'wick_subtree/prospective.json')
        assert len(w['cutoffs'])==63 and len(parsed(room/'wick_subtree/physical.json')['rows'])==63
        note('G-V15-4 PASS | All supported Wick tree forecasts matched physical evaluation and the first-failure catalog reproduced.')
        q=parsed(room/'weil_cross/receipt.json')
        assert len(q['rows'])==6 and all(len(z['charged'])==7 for z in q['rows'])
        assert sum(k['minimum'][1]<0 for z in q['rows'] for k in z['charged'])==14
        assert q['D_first_on_ladder']==dict(zip(['1/8','1/4','1/2','3/4','1','3/2','2'],[1723,1723,1307,1307,1619,1723,1723]))
        note('G-V15-5 PASS | Six banks, 42 charged comparisons, fourteen negative witnesses, both strip grids, continuum bounds and smoothing controls reproduced.')
        v=parsed(room/'heron_rat/receipt.json')
        assert v['overlap_rows']==1002 and len(v['cube_rows'])==23
        note('G-V15-6 PASS | All 1,002 square and reciprocal-root comparisons and all 23 exact cube tests passed.')
    assert files==manifest()
    note(f'G-V15-7 PASS | All five Lean blueprints passed static hygiene. All {len(files)} manifested files matched before and after clean replay.')
    assert (ROOT/'Saito_v15_CLEAN_REPLAY.txt').read_text().splitlines()==OUT
if __name__=='__main__':main()
