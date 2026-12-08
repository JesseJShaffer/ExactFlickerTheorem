"""Check the delivered evidence; optional clean-room replay of named controls."""
from pathlib import Path
import hashlib,sys,subprocess,tempfile,shutil
ROOT=Path(__file__).resolve().parent

def check_manifest(path,base):
    count=0
    for line in path.read_text().splitlines():
        if not line.strip():continue
        digest,name=line.split(maxsplit=1);name=name.lstrip('*');assert hashlib.sha256((base/name).read_bytes()).hexdigest()==digest,name;count+=1
    return count

def replay():
    names=['flicker_gate','face_gate','replay_controls'];files=['fg_engine.py','advance.py','gated.py']+[n+'.py' for n in names]
    for k in (1,2):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);(p/'results').mkdir()
            for f in files:shutil.copyfile(ROOT/f,p/f)
            for n in names:
                subprocess.run([sys.executable,'-B',str(p/(n+'.py'))],cwd=p,check=True,stdout=subprocess.DEVNULL)
                assert (p/'results'/(n+'.json')).read_bytes()==(ROOT/'results'/(n+'.json')).read_bytes(),n
            print('clean-room replay',k,'3/3 byte-identical')
if __name__=='__main__':
    if '--replay-only' not in sys.argv:
        print('package payloads',check_manifest(ROOT/'SHA256SUMS.txt',ROOT));print('forecast files',check_manifest(ROOT/'FORECAST_COMMITMENTS.txt',ROOT));print('companion payloads',check_manifest(ROOT/'inputs/00_manifest_and_rules/MANIFEST_SHA256.txt',ROOT/'inputs'))
    if '--replay' in sys.argv or '--replay-only' in sys.argv:replay()
