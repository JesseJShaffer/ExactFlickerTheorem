"""Stage only the enumerated source inputs for the W1, W2 and W4 commitments."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json,os,shutil,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
ENV=dict(os.environ,PYTHONHASHSEED='0',PYTHONDONTWRITEBYTECODE='1',PYTHONOPTIMIZE='0',
         OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
def digest(p):return sha256(p.read_bytes()).hexdigest()
def install(room,names):
    for n in names:
        p=room/n;p.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(ROOT/n,p)
def execute(room,args):
    cp=subprocess.run([sys.executable,'-B',*args],cwd=room,env=ENV,capture_output=True,text=True)
    if cp.returncode:raise RuntimeError(str(args)+'\n'+cp.stdout+cp.stderr)
def many(room,jobs,workers=4):
    with ThreadPoolExecutor(max_workers=workers) as pool:list(pool.map(lambda s:execute(room,s),jobs))
def source_lists():
    base={
     'pillar_lp':['verify.py','model.py','algebra.py','logs.py','check.py','groups16.py','eliminate.cpp','large.py'],
     'selberg':['arithmetic.py','forecast.py','quotient.py'],
     'gears':['pillar_forecast.py','packing.py','common.py','prices.py','v15groups.py','drift.py','stage_forecast.py']}
    names=[f'{d}/{k}' for d,ks in base.items()for k in ks]
    names+=sorted(str(p.relative_to(ROOT))for p in (ROOT/'pillar_lp/witnesses').glob('*.json'))
    return names
def forecasts(room):
    assert not any(room.iterdir())
    install(room,source_lists())
    jobs=[['pillar_lp/verify.py'],['selberg/forecast.py'],['gears/pillar_forecast.py'],['gears/packing.py'],['pillar_lp/large.py'],['gears/drift.py'],['gears/stage_forecast.py']]
    many(room,jobs)
    execute(room,['selberg/quotient.py'])
    outputs=('pillar_lp/prospective.json','pillar_lp/extended_forecast.json','gears/drift_audit.json','gears/stage_forecast.json','selberg/prospective.json','selberg/quotient_audit.json','gears/pillar_forecast.json','gears/packing_forecast.json')
    for n in outputs:
        d=json.loads((room/n).read_bytes())
        assert d['target_label_queries']==0 and d['evidence_class']=='CERTIFIED_FINITE'
        assert (room/n).read_bytes()==(ROOT/n).read_bytes(),n
    return ''.join(digest(room/n)+'  '+n+'\n' for n in sorted(outputs))
