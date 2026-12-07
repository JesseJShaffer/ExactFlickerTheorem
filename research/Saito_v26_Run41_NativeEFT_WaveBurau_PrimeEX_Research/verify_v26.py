"""Run41 integrity, fresh isolated numerical source replay, and exact peer comparison."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib,json,os,shutil,subprocess,sys,tempfile,zipfile
from pathlib import Path
import assemble,lean_check
ROOT=Path(__file__).resolve().parent
SEAL='440b43f5bf56356688eacc06432672eb9d3dd1b53d352de9cef47fbd54b9f398'
WORK={
 'w1':(['w1/run.py'],['w1/'+x for x in ('census.json','frames.json','multi.json','peer.json','pronic.i32d.gz')]),
 'w2':(['w2/run.py','--write'],['w2/receipt.json','w2/peer.json']),
 'primeex':(['w3_primeex/run.py'],['w3_primeex/receipt.json','w3_primeex/peer.json']),
 'gt':(['gt/run.py'],['gt/receipt.json','gt/peer.json']),
 'blueprints':(['validation/check.py'],['validation/blueprints.json']),
 'assembly':(['assemble.py'],['CROSSCHECK_R41_S26.json','GUARD_RECEIPT.json'])}
def members(d):
 return sorted(p.relative_to(d).as_posix() for p in d.rglob('*') if p.is_file() and not {'.git','__pycache__'}.intersection(p.relative_to(d).parts) and p.suffix!='.pyc')
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def check_manifest(root,file):
 lines=(root/file).read_text().splitlines();seen=set()
 for line in lines:
  h,n=line.split('  ',1)
  if n in seen or Path(n).is_absolute() or '..' in Path(n).parts:raise ValueError('invalid member '+n)
  if sha(root/n)!=h:raise ValueError('digest mismatch '+n)
  seen.add(n)
 return seen
def sealed(root):
 if sha(root/'FORECAST_COMMITMENTS.txt')!=SEAL:raise ValueError('forecast seal')
 if check_manifest(root,'FORECAST_COMMITMENTS.txt')!={f'forecasts/W{i}.txt' for i in range(1,5)}:raise ValueError('forecast membership')
def verify():
 if not __debug__:raise ValueError('Python assertions are required')
 sealed(ROOT);base=ROOT/'inputs/v25'
 assert check_manifest(base,'SHA256SUMS.txt')==set(members(base))-{'SHA256SUMS.txt'}
 assert check_manifest(ROOT,'SHA256SUMS.txt')==set(members(ROOT))-{'SHA256SUMS.txt'}
 assert assemble.build()==assemble.load('CROSSCHECK_R41_S26.json')
 assert assemble.guards()==assemble.load('GUARD_RECEIPT.json')
 assert lean_check.scan()==assemble.load('validation/blueprints.json')['static']
 print('Verified',len(members(ROOT))-1,'manifest payloads, v25 historical input, four prospective commitments and exact neutral peer schema.',flush=True)
def run_suite(name,stage):
 cmd,files=WORK[name]
 with tempfile.TemporaryDirectory(prefix='cache-',dir=stage.parent) as work:
  env=dict(os.environ,TMPDIR=work,PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='2',MKL_NUM_THREADS='1')
  proc=subprocess.run([sys.executable,'-B',*cmd],cwd=stage,env=env,capture_output=True,text=True)
  if proc.returncode:raise RuntimeError(name+' failed\n'+proc.stdout[-4000:]+proc.stderr[-4000:])
 for f in files:
  if sha(ROOT/f)!=sha(stage/f):raise ValueError('fresh source mismatch: '+f)
 print(name+': '+str(len(files))+' generated files byte-identical',flush=True)
def replay():
 products={f for _,paths in WORK.values() for f in paths}
 with tempfile.TemporaryDirectory(prefix='saito26-') as work:
  stage=Path(work)/'release';stage.mkdir()
  for n in members(ROOT):
   if n in products or n in ('SHA256SUMS.txt','CLEAN_REPLAY.txt'):continue
   if not n.startswith('inputs/') and (n.endswith('.md') or n.endswith('.txt') and not n.startswith('forecasts/') and n!='FORECAST_COMMITMENTS.txt'):continue
   dst=stage/n;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/n,dst)
  assert not any((stage/f).exists() for f in products)
  sealed(stage)
  with ThreadPoolExecutor(max_workers=3) as pool:
   jobs=[pool.submit(run_suite,k,stage) for k in ('w1','w2','primeex','gt','blueprints')]
   for job in jobs:job.result()
  run_suite('assembly',stage)
 print('Source-only replay passed:',len(products),'generated files byte-identical.',flush=True)
def archive(dest):
 if ROOT in dest.resolve().parents:raise ValueError('choose a ZIP location outside the package')
 with zipfile.ZipFile(dest,'w') as z:
  for n in members(ROOT):
   i=zipfile.ZipInfo(ROOT.name+'/'+n,(1980,1,1,0,0,0));i.create_system=3;i.external_attr=0o100644<<16
   i.compress_type=zipfile.ZIP_STORED if n.endswith('.gz') else zipfile.ZIP_DEFLATED
   with (ROOT/n).open('rb') as f,z.open(i,'w') as out:shutil.copyfileobj(f,out)
 print(sha(dest),dest.name)
def compare(peer):
 def diff(a,b,p=''):
  if isinstance(a,dict):
   for k in a:yield from diff(a[k],b[k],(p+'.'+k).strip('.'))
  elif a!=b:yield p
 b=json.loads(peer.read_text());a=assemble.build()
 assemble.shape(assemble.load('inputs/peer_schema.json'),b)
 fields=list(diff(a,b));print(json.dumps({'exact_equal':not fields,'different_fields':fields},indent=2));return int(bool(fields))
if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--full',action='store_true');p.add_argument('--peer',type=Path)
 p.add_argument('--lean-project',type=Path);p.add_argument('--zip',type=Path);a=p.parse_args()
 verify()
 if a.full:replay()
 if a.lean_project:print(json.dumps(lean_check.build(a.lean_project),indent=2,sort_keys=True))
 if a.zip:archive(a.zip)
 if a.peer:raise SystemExit(compare(a.peer))
