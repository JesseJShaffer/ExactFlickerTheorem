"""Verify intake, regenerate every numerical receipt, scan Lean, and compare ZIP bytes."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from math import isqrt
import argparse, json, os, re, shutil, subprocess, sys
sys.dont_write_bytecode=True
from rebuild_zip import ROOT,NAME,manifest,build

SPEC='Saito_Special_Mission_ERH2_CubicLaplace_Sech_HigherOrder_StripPositive.md'
COMP='Saito_ERH2_Special_Companion_Bundle.zip'
SPIN='306738c14998f7324626dab85deddf1a3f63aada21ad4d6f486f96f44dc026c1'
CPIN='2f1173d3dbf3f38923d696fc5e36f9e57f6d595c040002493fd68772c3d983bb'
DS=(163,427,643,1007,1307,1451,1723,10007,20011,30011,50023,100003,100151)
TOKENS=('sorry','admit','omega','lia','decide','native_decide','bv_decide','axiom','maxRecDepth','maxHeartbeats','ℝ','ℂ','Real','Complex')
LEAN={'CubicQuarticLaplaceStripPositivityBridge','HyperbolicSecantAndUsinhStripPositivityBridge','HighConductorCentralNonvanishingAndRepulsionBridge'}

def intake(root):
    d=root/'mission'
    for n,pin in [(SPEC,SPIN),(COMP,CPIN)]:assert sha256((d/n).read_bytes()).hexdigest()==pin,n
    with ZipFile(d/COMP)as z:
        m=z.read('COMPANION_MANIFEST.txt')
        assert m==(d/'COMPANION_MANIFEST.txt').read_bytes() and z.testzip() is None
        rows=[line.split('  ',1)for line in m.decode().splitlines()]
        assert len(rows)==len({n for h,n in rows})==35
        assert sorted(z.namelist())==sorted(['COMPANION_MANIFEST.txt',*[n for h,n in rows]])
        assert all(sha256(z.read(n)).hexdigest()==h for h,n in rows)
def reject(text):
    return any(w.casefold() in text.casefold() for w in TOKENS) or bool(re.search(r'^\s*import\s+Mathlib\s*$',text,re.M))
def scan(root):
    for w in TOKENS:assert reject('/- '+w+' -/')
    assert reject('-- lia') and reject('import Mathlib\n')
    files=list(root.rglob('*.lean'));assert len(files)==3 and {p.stem for p in files}==LEAN
    for p in files:
        s=p.read_text();lines=s.splitlines();imports=[l for l in lines if l.startswith('import ')]
        assert p.parent==root/'RH/Research' and not reject(s) and len(lines)<150
        assert imports and all(re.fullmatch(r'import Mathlib\.[\w.]+',i)for i in imports)
        assert 'ℚ' in s and 'theorem ' in s
def verified_rows(root):
    def data(p):return json.loads((root/p).read_bytes())
    b=data('banks/bank.json');assert len(b['records'])==84 and {int(d) for d in b['character_audit']}==set(DS)
    assert len({tuple(map(int,k.split(',')[:2])) for k in b['records'] if k.split(',')[1]!='0'})==8
    assert all(f'{d},0,{d*d}' in b['records'] and b['character_audit'][str(d)]['verified_residues']==d for d in DS)
    reg=data('banks/regression.json');assert reg['exact_parity'] and len(reg['rows'])==50
    assert len(data('banks/price_checks.json')['rows'])==84
    print('G-ERH2-1 PASS | 2 input pins, 35/35 companion payloads, 84 bank rows, 13 character tables, 8 pair banks and 50/50 K2 regression rows.',flush=True)
    r=data('operators/ladder.json')['rows'];assert len(r)==40
    primary=[q for q in r if q['X']==(q['D']**2 if q['D']<=20011 else 50000000)]
    def win(q,k):return q[k][q[k]['cone']]['margin'][0]>0
    assert len(primary)==13 and sum(win(q,'pair') for q in primary)==12 and sum(win(q,'central') for q in primary)==5
    families={'K1','K2','K3','K4','USINH','SECH1','K23','cone'}
    assert all(set(q[role])==families for q in r for role in ('central','pair'))
    covers=data('operators/covers.json')['rows'];assert all(not v['unresolved'] and v['admissible_interval_cover'] for z in covers for v in z['families'].values())
    for q in r:
        for n,k in [(1,'central'),(2,'pair')]:
            if not win(q,k):assert any(z['D']==q['D'] and z['multiplicity']==n and z['X']>=q['X'] for z in covers)
    direct=data('banks/direct.json')['rows'];assert {q['D']for q in direct}=={1007,1307,1451,10007} and len(direct)==5 and all(q['charged_single_lower_ticks_1e12']>0 and q['charged_pair_lower_ticks_1e12']>0 for q in direct)
    assert len(data('banks/central_control.json')['rows'])==13 and all(z['charged_positive_lower_ticks_1e9']>0 for z in data('banks/central_control.json')['rows'])
    assert data('banks/real_control.json')['all_s_uniform_lower_ticks_1e9']>0
    print('G-ERH2-2 PASS | 40 ladder rows, continuous parameter covers, 4 unbinned D² checks and 5M control; direct Dirichlet checks separately verified.',flush=True)
    sys.path.insert(0,str(root/'operators'))
    from evaluate import admission
    from fractions import Fraction
    assert not admission('K4',-2) and not admission('K4',1) and admission('K4',Fraction(131,100))
    mix=data('laws/mixing.json')['mixing'];assert len(mix)==7 and all(v['lower_sturm_nonnegative'] and v['mu_upper_ticks']==v['mu_lower_ticks']+1 for v in mix)
    assert len(data('laws/ceilings128.json')['rows'])==48 and len(data('depth/depth.json')['rows'])==780
    d=data('operators/depth_covers.json')['rows'];assert len(d)==195 and len({(q['D'],q['family'],q['c0'])for q in d})==195
    assert all(q['minimum_theta2']==1 or q['smaller_prefix_proof']['status']=='infeasible_every_scale' for q in d)
    print('G-ERH2-3 PASS | Algebraic gates, seven sharp mixing brackets, 48 doubly priced model floors and 195 minimum-depth cases.',flush=True)
    g=data('geometry/maps.json');cx=data('checks/cross.json')
    assert len(g['vertical'])==13*6 and len(g['repulsion'])==9*8 and len(g['rays'])==22
    assert all(v>0 for v in cx['smallest_margin_after_second_full_width_debit_1e15'].values())
    assert cx['MPFR_precision_bits']==128 and cx['positive_tests']['height_endpoint']>0
    rr=[v for v in g['repulsion'] if v['beta1']=='diagonal'];assert sum(v['families']['CONE'][0]==g['beta_ordinate_scale']//2 for v in rr)==6
    print('G-ERH2-4 PASS | 78 vertical sections, 72 pair-threshold rows, nine pair/horizon controls; all reported positive witnesses survive the second native width debit.',flush=True)
    scan(root);print('G-ERH2-5 PASS | 3 narrow rational blueprints; raw-source bans and comment-injected lia scanned.',flush=True)
def run(archive):
    if sys.flags.optimize:raise ValueError('Python assertions must be active.')
    pins=manifest(ROOT);intake(ROOT);scan(ROOT)
    with TemporaryDirectory(prefix='saito_erh2_replay_') as t:
        tmp=Path(t);source=tmp/'input.zip'
        if archive:
            source=archive.resolve()
        elif (ROOT.parent/(NAME+'.zip')).is_file():
            source=ROOT.parent/(NAME+'.zip')
        else:
            build(ROOT,source)
        with ZipFile(source) as z:
            assert z.testzip() is None and sorted(z.namelist())==sorted(NAME+'/'+n for n in [*pins,'SHA256SUMS.txt'])
            z.extractall(tmp/'stage')
        stage=tmp/'stage'/NAME;assert manifest(stage)==pins;intake(stage)
        receipts={p for p in pins if p.endswith(('.json','.csv'))}
        for p in receipts:(stage/p).unlink()
        rt=tmp/'runtime';rt.mkdir()
        env={**os.environ,'TMPDIR':str(rt),'PYTHONHASHSEED':'0','PYTHONOPTIMIZE':'0','PYTHONDONTWRITEBYTECODE':'1','OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1','MKL_NUM_THREADS':'1'}
        def cmd(s):
            subprocess.run([sys.executable,'-B',*s.split()],cwd=stage,env=env,check=True)
        def sequence(xs):
            for s in xs:cmd(s)
        def batch(*lanes):
            with ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(sequence,lanes))
        batch(['banks/bank_build.py'],['laws/mixing.py','laws/ceilings.py','laws/reprice.py'],['banks/central_control.py','banks/real_control.py'])
        batch(['banks/regression.py','banks/direct.py','banks/price_checks.py'],
              ['operators/ladder.py ladder','operators/ladder.py covers','operators/ladder.py hybrid'],
              ['depth/depth.py','geometry/maps.py','operators/depth_covers.py'])
        cmd('checks/cross.py')
        assert all((stage/p).is_file() and sha256((stage/p).read_bytes()).hexdigest()==pins[p] for p in receipts)
        verified_rows(stage);assert manifest(stage)==pins
        rebuilt=tmp/'rebuilt.zip';build(stage,rebuilt);assert rebuilt.read_bytes()==source.read_bytes()
        print(f'G-ERH2-6 PASS | {len(receipts)} regenerated JSON/CSV files; {len(pins)}/{len(pins)} manifested files; byte-identical ZIP {sha256(rebuilt.read_bytes()).hexdigest()}.',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('archive',nargs='?',type=Path);run(p.parse_args().archive)
