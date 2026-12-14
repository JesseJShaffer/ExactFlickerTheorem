"""Fresh-source replay with byte comparisons of every derived JSON and CSV."""
import hashlib,json,os,re,shutil,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
ROOT=Path(__file__).resolve().parent
DS=(163,427,643,1007,1307,1451,1723,10007,20011)
M='mission/Saito_Special_Mission_ERH_ExplicitPole_StripPositive_Operators.md'
C='mission/Saito_ERH_Special_Companion_Bundle.zip'
PIN=('290296958d8d60f3796d105e84566591cbfc7c3d5fa858d3260f4ae8d045025d','9f47f3718a7b4d359cb4e5f27c28011bfb23eec39a3930e3ad7acbd7db77cdd3')
def digest(b):return hashlib.sha256(b).hexdigest()
def manifest():
    refs={}
    for line in (ROOT/'SHA256SUMS.txt').read_text().splitlines():
        h,k=line.split('  ',1)
        assert k not in refs and re.fullmatch('[a-f0-9]{64}',h)
        refs[k]=h
    assert not any(p.is_symlink() for p in ROOT.rglob('*'))
    actual={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in ROOT.rglob('*') if p.is_file() and p.name!='SHA256SUMS.txt'}
    assert actual==refs
    return refs
def intake():
    assert tuple(digest((ROOT/k).read_bytes()) for k in (M,C))==PIN
    with ZipFile(ROOT/C) as z:
        assert z.testzip() is None
        raw=z.read('COMPANION_MANIFEST.txt')
        assert raw==(ROOT/'mission/COMPANION_MANIFEST.txt').read_bytes()
        refs=[t.split(None,1) for t in raw.decode().splitlines()]
        assert len(refs)==len(set(n for h,n in refs))==26
        assert sorted(z.namelist())==sorted(['COMPANION_MANIFEST.txt']+[n for h,n in refs])
        assert all(digest(z.read(n))==h for h,n in refs)
def lean():
    bs=sorted(ROOT.glob('**/*.lean'));assert len(bs)==3
    for p in bs:
        src=p.read_text()
        assert p.parent==ROOT/'RH/Research' and len(src.splitlines())<150
        assert 'theorem ' in src and not re.search(r'^\s*import\s+Mathlib\s*$',src,re.M)
        assert not re.search(r'sorry|admit|omega|decide|axiom|maxRecDepth|maxHeartbeats|ℝ|ℂ',src,re.I)
        assert all('Real' not in line and 'Complex' not in line for line in src.splitlines() if line.startswith('import '))
def main():
    assert not sys.flags.optimize
    initial=manifest();intake();lean()
    notes=[]
    def note(s):notes.append(s);print(s,flush=True)
    with TemporaryDirectory(prefix='erh_generated_') as d:
        room=Path(d)
        for k in initial:
            if k.endswith(('.py','.cpp')) or k.startswith('mission/') or k=='compare_v15/v14_native_receipt.json':
                p=room/k;p.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(ROOT/k,p)
        outputs={p for p in initial if p.endswith(('.json','.csv'))} - {'compare_v15/v14_native_receipt.json'}
        assert not any((room/k).exists() for k in outputs)
        env=dict(os.environ,PYTHONOPTIMIZE='0',PYTHONHASHSEED='0',PYTHONDONTWRITEBYTECODE='1',
                 OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1')
        def run(args):
            cp=subprocess.run([sys.executable,'-B',*args],cwd=room,env=env,text=True,capture_output=True)
            if cp.returncode:raise RuntimeError(' '.join(args)+'\n'+cp.stdout+cp.stderr)
        def concurrent(*jobs):
            with ThreadPoolExecutor(max_workers=len(jobs)) as pool:list(pool.map(run,jobs))
        def obj(name):return json.loads((room/name).read_bytes())
        def check(names):
            for k in names:assert digest((room/k).read_bytes())==initial[k],k
        concurrent(['pole_engine/bank_build.py'],['prefix_horizon/hybrid.py'],['prefix_horizon/irrational_audit.py'],
                   ['prefix_horizon/asymptotic.py'],['prefix_horizon/horizon_floor.py','--write'])
        concurrent(['pole_engine/bank_audit.py'],['pole_engine/optimize.py'],['strip_2d/run.py','--write'],
                   ['prefix_horizon/discrepancy.py'],['pole_engine/recon_check.py'])
        run(['compare_v15/run.py'])
        run(['pole_engine/bank_native.py'])
        found={str(p.relative_to(room)) for p in room.rglob('*') if p.is_file() and str(p.relative_to(room)) in outputs}
        assert found==outputs
        check(outputs)
        b=obj('pole_engine/bank.json');assert len(b['records'])==60
        assert set(map(int,b['character_audit']))==set(DS)|{1187,1619}
        required={(v,k) for v in DS for k in range(1,7 if v<10000 else 5)}
        from math import isqrt
        assert all(f'{v},0,{isqrt(v**k)}' in b['records'] for v,k in required)
        assert len(obj('pole_engine/bank_audit.json')['prefix_checks'])==60
        na=obj('pole_engine/bank_native.json')['independent_strict_checks']
        assert na['E1_least_remaining_margin_lower_ticks_1e12']>0 and na['E4_least_remaining_margin_lower_ticks_1e12']>0
        assert na['E3_maximum_inward_shift_ticks_2pow22']==0
        note('G-ERH-1 PASS | Both input hashes, all 26 companion members, 60 prime banks, directed native receivers and independent arithmetic audits matched.')
        rows=obj('pole_engine/operators.json')['rows']
        assert {(q['D'],q['theta2']) for q in rows}==required and len(rows)==50
        for q in rows:
            for fam in ('K1','K2','K3'):
                v=q[fam];a,b=v['pair_beta_1e6']
                assert 500000<=a<=b<=1000000 and b-a<=4
                if b<1000000:assert v['pair']['margin_1e12'][0]>0
                assert v['central_test'] in ('excluded','infeasible_on_continuous_domain')
                assert (v['central']['margin_1e12'][0]>0)==(v['central_test']=='excluded')
        squares=[q for q in rows if q['theta2']==4];assert all(q['K2']['pair_beta_1e6']==[500000,500000] for q in squares)
        assert {q['D'] for q in squares if q['K2']['central_test']=='excluded'}=={1007,1307,1451}
        note('G-ERH-2 PASS | 150 outward real-pair optima and 150 independent single-central tests across all 50 primary prefixes matched.')
        bz=obj('prefix_horizon/bisection.json')['rows']
        assert len(bz)==9 and all(len(x['theta2_min'])==5 for x in bz)
        assert len(obj('prefix_horizon/hybrid_law.json')['rows'])==213
        assert len(obj('prefix_horizon/asymptotic.json')['benchmark'])==6
        note('G-ERH-3 PASS | All 45 first-prefix tests, nine character discrepancies, analytic ceiling and sharp hybrid boundary receipts matched.')
        z=obj('strip_2d/regions.json'); assert len(z['quadratic'])==13 and len(z['biquadratic'])==6
        assert all([s['positive_height_multiplicity'] for s in q['sections']]==[2,4,4,4,4,4] for q in z['quadratic'])
        assert all(len(p['sections'])==8 for p in z['biquadratic'])
        note('G-ERH-4 PASS | Thirteen quadratic maps, 234 height entries and six quartic joint-exclusion maps matched.')
        comp=obj('compare_v15/comparison.json')['rows'];assert len(comp)==126
        assert sum(x['pole_killed_conditional_crossing'] for x in comp)==28
        assert all(x['explicit']['K2']['pair_excluded'] for x in comp)
        note('G-ERH-5 PASS | 126 side-by-side cells matched the v15 or explicitly identified v14 controls at both depths.')
    assert manifest()==initial
    note(f'G-ERH-6 PASS | Three narrow rational Lean blueprints passed static checks. All {len(initial)} manifested payload files matched.')
    assert '\n'.join(notes)+'\n'==(ROOT/'Saito_ERH_CLEAN_REPLAY.txt').read_text()
if __name__=='__main__':main()
