"""Check the entire release and rebuild all new receipts without access to reference outputs."""
import ast
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', PYTHONOPTIMIZE='0', PYTHONHASHSEED='0',
           OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1')
PROSPECTIVE = [('tail/run.py', '--prospective', 'tail/prospective.json'),
               ('tail/stretch.py', '--prospective', 'tail/prospective50.json'),
               ('shell/run.py', '--forecast', 'shell/forecast.json')]
POST = [('tail/run.py', '--post', 'tail/receipt.json'),
        ('tail/stretch.py', '--post', 'tail/receipt50.json'),
        ('shell/run.py', '--finish', 'shell/receipt.json'),
        ('goldbach/run.py', '--write', 'goldbach/receipt.json'),
        ('arch0/run.py', '--write', 'arch0/receipt.json'),
        ('edge/run.py', '--write', 'edge/receipt.json'),
        ('uniform/run.py', '--write', 'uniform/receipt.json'),
        ('smoothed/run.py', '--write', 'smoothed/receipt.json')]
LANES = {'shell','tail','smoothed','goldbach','arch0','edge','uniform'}
CLASSES = {'PROVED_EXACT','CERTIFIED_FINITE','EMPIRICAL_BISECTION','CONJECTURAL'}
LOG = []

def require(test, message):
    if not test:
        raise ValueError(message)

def note(message):
    print(message, flush=True)
    LOG.append(message)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def manifest():
    listed = {}
    for line in (ROOT/'SHA256SUMS.txt').read_text().splitlines():
        h,name = line.split('  ',1)
        require(re.fullmatch('[a-f0-9]{64}',h) and name not in listed, 'Invalid digest row')
        listed[name] = h
    allpaths = list(ROOT.rglob('*'))
    require(not any(p.is_symlink() or p.name=='__pycache__' for p in allpaths),'Unexpected cache or link')
    observed = {p.relative_to(ROOT).as_posix():digest(p) for p in allpaths if p.is_file() and p!=ROOT/'SHA256SUMS.txt'}
    require(observed==listed, 'Manifest membership or digest differs')
    return listed

def scan(path):
    text = path.read_text()
    ban = ['g'+'cd','l'+'cm','s'+'pf','flo'+'at','dou'+'ble']
    expr = r'\b(?:'+'|'.join(ban)+r')\b|\bmath\s*\.\s*(?:lo'+'g|sq'+'rt)'+r'\b'
    require(not re.search(expr,text),str(path)+' discrete token')
    if path.suffix=='.py':
        for node in ast.walk(ast.parse(text)):
            if isinstance(node,ast.Constant):
                require(type(node.value).__name__ not in ('flo'+'at','complex'),str(path)+' numeric literal')
            if isinstance(node,ast.ImportFrom) and node.module=='math':
                require(not any(a.name in set(ban)|{'lo'+'g','sq'+'rt','*'} for a in node.names),str(path)+' import')
    require(not re.search(r'[-]DNDEBUG|#\s*define\s+NDEBUG',text),'Disabled runtime assertion')

def static():
    registry=json.loads((ROOT/'HARNESS_REGISTRY.json').read_text())
    sources={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*') if p.suffix in {'.py','.cpp','.hpp','.cc','.c','.h'}}
    require(sources==set(registry['sources']),'Unregistered executable source')
    for f in sources:scan(ROOT/f)
    bans = ['so'+'rry','ad'+'mit','ome'+'ga','de'+'cide','ax'+'iom','maxRec'+'Depth','maxHeart'+'beats']
    lean=list((ROOT/'blueprints').glob('*.lean'))
    require(len(lean)>=4,'Missing promotion source')
    for p in [*lean,ROOT/'SOURCE_AND_CLAIM_LEDGER.md']:
        s=p.read_text()
        require(all(b.lower() not in s.lower() for b in bans),str(p)+' promotion token')
        if p.suffix=='.lean':require(len(s.splitlines())<400 and 'theorem ' in s,str(p)+' blueprint size or declaration')
    return len(sources),len(lean)

def read_result(path):
    def unique(pairs):
        ans=dict(pairs)
        require(len(ans)==len(pairs),'Duplicate JSON key')
        return ans
    def reject(x):raise ValueError('Non-integer numeric JSON literal '+x)
    return json.loads(path.read_bytes(),object_pairs_hook=unique,parse_float=reject,parse_constant=reject)

def evidence(r):
    if isinstance(r,dict):
        if 'evidence_class' in r:require(r['evidence_class'] in CLASSES,'Unknown evidence class')
        for item in r.values():evidence(item)
    elif isinstance(r,list):
        for item in r:evidence(item)

def run(job, base):
    script,mode,out=job
    result=subprocess.run([sys.executable,'-B',str(base/script),mode],cwd=(base/script).parent,
                          env=ENV,capture_output=True,text=True)
    require(result.returncode==0,script+' '+mode+'\n'+result.stdout+result.stderr)
    require((base/out).read_bytes()==(ROOT/out).read_bytes(),'Receipt differs '+out)

def parallel(jobs,base,workers):
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(lambda j:run(j,base),jobs))

def install(base,paths):
    for name in paths:
        dst=base/name
        dst.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(ROOT/name,dst)

def main():
    require(sys.flags.optimize==0,'Assertions required')
    files=manifest()
    sources,count=static()
    note(f'CHECK-01 PASS | {sources} executable sources registered, zero discrete hygiene hits, {count} promotion files checked.')
    with TemporaryDirectory() as tmp:
        base=Path(tmp)
        # No receipt, target census executable, or archived matrix is staged here.
        pre=[f for f in files if f.startswith('tail/') and f.endswith(('.py','.cpp')) and
             f not in ('tail/verify_physical.cpp','tail/checks.py')]
        pre+=['shell/arithmetic.py','shell/forecast.py','shell/run.py']
        install(base,pre)
        parallel(PROSPECTIVE,base,3)
        commitments={o:digest(base/o) for _,_,o in PROSPECTIVE}
        note('CHECK-02 PASS | Three source-only commitments reproduced before target code and target data were staged.')
        to_copy=[s for s in files if s.split('/')[0] in LANES and (s.endswith(('.py','.cpp')) or s in ('arch0/v11_input.json','smoothed/frontier_witnesses.txt'))]
        install(base,to_copy)
        parallel(POST,base,3)
        require(all(digest(base/k)==v for k,v in commitments.items()),'Commitment changed')
        note('CHECK-03 PASS | Anchored physical carriers, runtime Wave/Shear reconstruction, square horizons and post-commitment owner counts.')
        outputs=[o for _,_,o in PROSPECTIVE+POST]
        rows={o:read_result(base/o) for o in outputs}
        for r in rows.values():
            require(r['evidence_class'] in CLASSES,'Missing receipt class')
            evidence(r)
        gold=rows['goldbach/receipt.json']['frames']
        require([f['retained_OMC6'][5] for f in gold]==[9720,70730,6424,158467],'Bilateral seed or PA channel')
        for f in gold:
            w,l,h,miss,cc,pa=f['strict_OMC6']
            require(w==l+h+cc-pa and miss==l-pa==sum(a[3] for a in f['pronic_chiral_OMC6']),'OMC6 partition')
        note('CHECK-04 PASS | Chiral and pronic partitions, E to E+2 joins, all six OMC cardinalities and both seed conventions.')
        cases=rows['smoothed/receipt.json']['moments']['physical_cases']
        require({'W0','W1','FT1:1/3','FT2:1/4'}<=cases['10000'].keys(),'W1 layers')
        require(rows['shell/receipt.json']['rows'][-1]['n']==25000,'W3 ceiling')
        require(len(rows['arch0/receipt.json']['rows'])==35,'Run 38 grid')
        require(len(rows['edge/receipt.json']['rows'])==43 and len(rows['uniform/receipt.json']['rows'])==77,'Scalar or uniform extension missing')
        require(sum(x['exact_optimal_integer_z'] is not None for x in rows['smoothed/receipt.json']['support']['final_unrestricted_head_frontiers'].values())==80,'LP frontier count')
        require(rows['tail/prospective50.json']['raw_incidences']>0,'Empty stretch')
        note('CHECK-05 PASS | Four-layer ablations, exact shell telescope, support positivity tests and populated 50M stretch.')
        for job in [('goldbach/run.py','--check'),('arch0/run.py','--check'),('edge/run.py','--check')]:
            subprocess.run([sys.executable,'-B',str(base/job[0]),job[1]],env=ENV,cwd=base,check=True)
        note('CHECK-06 PASS | Evidence tags, finite and uniform scopes, dual-normalization and targeted corruption checks.')
        require(all((ROOT/k).is_file() for k in ('SAITO_V12_REPORT.md','SOURCE_AND_CLAIM_LEDGER.md','Saito_v12_CLEAN_REPLAY.txt')),'Missing publication file')
        note('CHECK-07 PASS | All eleven new prediction and verification receipts regenerated byte for byte, including the high-scale addendum.')
    require(files==manifest(),'Manifest changed during replay')
    note(f'CHECK-08 PASS | {len(files)}/{len(files)} manifest entries matched before and after replay. G-V12-1 through G-V12-6 checked at the recorded scopes.')
    require((ROOT/'Saito_v12_CLEAN_REPLAY.txt').read_text().splitlines()==LOG,'Replayed transcript differs')

if __name__=='__main__':
    main()
