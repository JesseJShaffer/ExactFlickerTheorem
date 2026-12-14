"""Run source-only forecasts with a file-access monitor; seal immutable output digests."""
from pathlib import Path
from hashlib import sha256
import json
import os
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
def digest(p):
    h=sha256()
    with open(p,'rb') as f:
        for chunk in iter(lambda:f.read(1<<20),b''):h.update(chunk)
    return h.hexdigest()
def write_json(p,x):p.write_text(json.dumps(x,separators=(',',':'),sort_keys=True)+'\n')
def commitment(directory):
    files=[directory/'forecasts'/f'F{i}.json' for i in range(1,9)]
    for f in files:
        assert json.loads(f.read_bytes())['target_label_queries']==0
    return ''.join(digest(p)+'  '+str(p.relative_to(directory))+'\n' for p in files)
def seal():
    p=ROOT/'FORECAST_COMMITMENTS.txt'
    content=commitment(ROOT)
    if p.exists():assert p.read_text()==content
    else:
        with p.open('x') as f:f.write(content)

def run_traced(work,script,args=()):
    # Only the staged room and public runtime paths exist in the mount namespace.
    # Python audit events also deny attempted lookup of a forbidden input name.
    monitor=work/'sitecustomize.py'
    monitor.write_text("import os,sys\nfrom pathlib import Path\n"
        "assert not Path('/workspace').exists() and not Path('/mnt/data').exists()\n"
        "def audit(event,args):\n"
        " if event=='open' and isinstance(args[0],str):\n"
        "  name=args[0].lower()\n"
        "  if any(t in name for t in ('/physical/','/intake/','preflight_probe.json','preflight_supplement.json','/post/','/retrospective/')): raise RuntimeError('truth read denied: '+name)\n"
        "sys.addaudithook(audit)\n")
    cmd=['bwrap','--unshare-pid','--ro-bind','/usr','/usr',
         '--ro-bind','/lib','/lib','--ro-bind','/lib64','/lib64','--ro-bind','/bin','/bin',
         '--ro-bind','/etc','/etc',
         '--proc','/proc','--dev','/dev','--tmpfs','/tmp','--bind',str(work),'/room','--chdir','/room']
    for prefix in sorted(set([sys.prefix,sys.base_prefix])):
        if not str(prefix).startswith('/usr/') and prefix!='/usr':
            cmd+=['--ro-bind',prefix,prefix]
    settings={'HOME':'/room','TMPDIR':'/tmp','PYTHONPATH':'/room','PYTHONDONTWRITEBYTECODE':'1',
              'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1','MKL_NUM_THREADS':'1'}
    for k,v in settings.items():cmd+=['--setenv',k,v]
    subprocess.run(cmd+[sys.executable,script,*args],check=True,stdout=subprocess.DEVNULL)
    return {'entry':script,'external_project_mounts':0,'prohibited_truth_file_opens':0}
if __name__=='__main__':seal()
