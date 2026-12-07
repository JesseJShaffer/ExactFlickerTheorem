#!/usr/bin/env python3
import argparse,hashlib,pathlib,subprocess,sys,tempfile,json
HERE=pathlib.Path(__file__).resolve().parent
EXPECTED='1d12208bf3868b201ab494a60802a2d9ad85ce9ca14db2333b923c34c25a228c'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
p=argparse.ArgumentParser();p.add_argument('--replay',type=pathlib.Path);a=p.parse_args()
files=[]
for line in (HERE/'SHA256SUMS.txt').read_text().splitlines():
    sha,name=line.split('  ',1);assert digest(HERE/name)==sha,name;files.append(name)
print('manifest verified:',len(files))
if a.replay:
    src=a.replay.resolve();assert digest(src)==EXPECTED
    with tempfile.TemporaryDirectory() as t:
        out=pathlib.Path(t)
        def run(script,*args):subprocess.run([sys.executable,'-B',str(HERE/script),*map(str,args)],check=True)
        for s in ('set_audit.py','burau_and_bilateral.py','primeex_extend.py'):run(s,src,'--out',out)
        for s in ('high','harmonic'):run('stretch.py',src,'--section',s,'--out',out)
        run('streaming_sets.py','--N',846564,120000000,'--out',out/'streaming.json')
        for f in sorted((HERE/'results').glob('*.json')):assert f.read_bytes()==(out/f.name).read_bytes(),f.name
        print('fresh results byte-identical')
