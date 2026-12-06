"""Generate forecasts in independent empty source-only rooms; seal all eight together."""
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import shutil,sys,json,subprocess,os
BASE=Path(__file__).resolve().parent
def room_sources(lane):
    p=BASE/'source_allowlist.json'
    return json.loads(p.read_bytes())[lane]
def run_lane(lane):
    allowed=room_sources(lane)
    assert allowed and all(p.startswith(lane+'/') and not any(label in p.lower() for label in ('preflight_audit','/post','/census','/receipts/')) for p in allowed)
    with TemporaryDirectory(prefix='saito19_forecast_') as td:
        loc=Path(td)
        for rel in allowed:
            f=BASE/rel;dest=loc/rel;dest.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(f,dest)
        (loc/'forecasts').mkdir()
        (loc/'sitecustomize.py').write_text("from pathlib import Path\nassert not any(Path(x).exists() for x in ['/workspace','/mnt/data','/mission/receipts','/mission/inputs','/mission/post','/mission/preflight_audit_only'])\n")
        cmd=['bwrap','--unshare-pid']
        for p in ['/usr','/bin','/lib','/lib64','/etc']:cmd+=['--ro-bind',p,p]
        for p in sorted({sys.prefix,sys.base_prefix}):
            if p!='/usr' and not p.startswith('/usr/'):cmd+=['--ro-bind',p,p]
        cmd+=['--proc','/proc','--dev','/dev','--tmpfs','/tmp','--ro-bind',str(loc),'/mission',
              '--bind',str(loc/'forecasts'),'/mission/forecasts','--chdir','/mission']
        for k,v in dict(PYTHONPATH='/mission',PYTHONHASHSEED='0',PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',HOME='/tmp',TMPDIR='/tmp').items():cmd+=['--setenv',k,v]
        proc=subprocess.run(cmd+[sys.executable,'-B']+([lane+'/run.py','--jobs','2'] if lane=='w2' else [lane+'/forecast.py']),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if proc.returncode:raise RuntimeError(lane+' '+proc.stdout.decode(errors='replace')[-4000:])
        result={p.name:p.read_bytes() for p in (loc/'forecasts').glob('F*.json')}
        expected={'w1':{1},'w2':{2,3,4},'w3':{5,6},'w4':{7,8}}[lane]
        assert set(result)=={f'F{x}.json' for x in expected},(lane,list(result))
        for b in result.values():
            o=json.loads(b);assert o['target_label_queries']==0 and o['evidence_class']=='PROSPECTIVE_SEALED'
        print(lane+' isolated forecasts '+','.join(sorted(result)),flush=True)
        return result
def run(dest,expected=None):
    dest.mkdir(parents=True,exist_ok=True);rows={};out=dest/'forecasts';out.mkdir(exist_ok=True)
    with ThreadPoolExecutor(4) as ex:
        tasks=[ex.submit(run_lane,'w'+str(i)) for i in range(1,5)]
        for task in tasks:
            for k,b in task.result().items():
                assert k not in rows;rows[k]=sha256(b).hexdigest();(out/k).write_bytes(b)
    assert sorted(rows)==[f'F{i}.json' for i in range(1,9)]
    seal=''.join(rows[k]+'  forecasts/'+k+'\n' for k in sorted(rows))
    if expected is not None:assert seal==expected
    temporary=dest/'FORECAST_COMMITMENTS.pending'
    temporary.write_text(seal);temporary.replace(dest/'FORECAST_COMMITMENTS.txt')
    return sha256(seal.encode()).hexdigest()
if __name__=='__main__':
    out=Path(sys.argv[1]) if len(sys.argv)>1 else BASE
    print(run(out,(BASE/'FORECAST_COMMITMENTS.txt').read_text() if (BASE/'FORECAST_COMMITMENTS.txt').exists() else None))
