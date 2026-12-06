"""Independently generate all eight forecasts without access to physical receivers or receipts."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json,os,shutil,subprocess,sys,tempfile
BASE=Path(__file__).resolve().parent
ALLOW={'w1':['support.py','collar.py'],'w2':['wick.cpp','independent.cpp','moment_port.cpp','moments.py','forecast.py'],'w3':['guard.py','forecast.py'],'w4':['forecast.py']}
def run(dest,expected=None):
    with tempfile.TemporaryDirectory(prefix='tp_source_only_') as folder:
        room=Path(folder)
        (room/'forecasts').mkdir()
        for k,files in ALLOW.items():
            (room/k).mkdir()
            for name in files:shutil.copyfile(BASE/k/name,room/k/name)
        (room/'sitecustomize.py').write_text("from pathlib import Path\nassert not any(Path(s).exists() for s in ('/workspace','/mnt/data','/mission/inputs','/mission/w3/post.py','/mission/receipts'))\n")
        cmd=['bwrap','--unshare-pid']
        for path in ['/usr','/bin','/lib','/lib64','/etc']:cmd+=['--ro-bind',path,path]
        for prefix in sorted({sys.prefix,sys.base_prefix}):
            if prefix!='/usr' and not prefix.startswith('/usr/'):cmd+=['--ro-bind',prefix,prefix]
        cmd+=['--dev','/dev','--proc','/proc','--tmpfs','/tmp','--bind',str(room),'/mission','--chdir','/mission']
        for k,v in dict(PYTHONPATH='/mission',PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',HOME='/tmp',TMPDIR='/tmp').items():cmd+=['--setenv',k,v]
        def launch(script):subprocess.run(cmd+[sys.executable,'-B',script],check=True)
        with ThreadPoolExecutor(4) as e:
            jobs=[e.submit(launch,x) for x in ('w1/support.py','w1/collar.py','w2/forecast.py','w3/forecast.py','w4/forecast.py')]
            for j in jobs:j.result()
        out=[];dest.mkdir(exist_ok=True,parents=True);(dest/'forecasts').mkdir(exist_ok=True)
        for i in range(1,9):
            rel=f'forecasts/F{i}.json';b=(room/rel).read_bytes();obj=json.loads(b);assert obj['target_label_queries']==0
            out.append(sha256(b).hexdigest()+'  '+rel)
            if (dest/rel).exists():assert (dest/rel).read_bytes()==b,rel
            (dest/rel).write_bytes(b)
        val='\n'.join(out)+'\n'
        if expected is not None:assert val==expected
        (dest/'FORECAST_COMMITMENTS.txt').write_text(val)
if __name__=='__main__':run(BASE,(BASE/'FORECAST_COMMITMENTS.txt').read_text() if (BASE/'FORECAST_COMMITMENTS.txt').exists() else None)
