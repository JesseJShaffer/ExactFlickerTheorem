"""Check frozen input hashes, regenerate measurements, and verify integer certificates."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import argparse, csv, io, json, os, subprocess, sys

BASE=Path(__file__).resolve().parent
P=sys.executable
SUITE=BASE/'inputs/GapEvolution_00_to_11_FirstIncidence_Suite.zip'
PRIOR=BASE/'inputs/Run39A_And_Saito_v21_All_JSON_Files.zip'
CLEAN_ENV={**os.environ,'PYTHONDONTWRITEBYTECODE':'1','PYTHONHASHSEED':'0'}
def run(args):
    return subprocess.run(list(map(str,args)),check=True,stdout=subprocess.PIPE,env=CLEAN_ENV).stdout

def check(blob,expected):
    if blob!=expected.read_bytes(): raise ValueError(f'Replay difference at {expected}')

def verify_manifest(path, manifest, digest):
    if sha256(path.read_bytes()).hexdigest()!=digest:raise ValueError(path)
    with ZipFile(path) as z:
        entries=[r.split('  ',1) for r in z.read(manifest).decode().splitlines()]
        assert len(set(z.namelist()))==len(z.namelist())==len(entries)+1
        assert {s for _,s in entries}==set(z.namelist())-{manifest}
        assert all(sha256(z.read(k)).hexdigest()==h for h,k in entries)
        return len(entries)

def verify(full=False):
    if not __debug__:raise RuntimeError('Run with Python assertions enabled.')
    manifest=BASE/'SHA256SUMS.txt'
    if manifest.exists():
        for line in manifest.read_text().splitlines():
            h,n=line.split('  ',1)
            assert sha256((BASE/n).read_bytes()).hexdigest()==h,n
    assert verify_manifest(SUITE,'MANIFEST_SHA256.txt','6b6fdbb36f96f6523b4831db4ff398b8c537089feb47f50c8d79d0b769262c9f')==40
    assert verify_manifest(PRIOR,'MANIFEST_SHA256.txt','dd62f3641ffc966aebf8c5a2a5e878d84417e2e5cad3655c2fcf38ab3c26b6c1')==27
    print('Intake: 40/40 suite entries and 27/27 paired comparison entries passed.',flush=True)
    with TemporaryDirectory() as tmp:
        b=Path(tmp); structural=BASE/'structural'; tile=BASE/'tiles'; search=BASE/'search'
        for exe,source in [('ray',structural/'ray_floor.cpp'),('join',structural/'wave_join.cpp'),('tile',tile/'tile_bound.cpp')]:
            run(['g++','-std=c++17','-O3',source,'-o',b/exe])
        def reproduce(args,name,reference):
            actual=run(args);check(actual,reference/name);(b/name).write_bytes(actual)
        reproduce([b/'ray',1854,19],'ray_floor.csv',structural)
        for head,waves,name in [(13,256,'join13.csv'),(17,64,'join17.csv'),(19,16,'join19.csv'),(19,128,'join19_stretch.csv')]:
            reproduce([b/'join',head,waves,1854],name,structural)
        reproduce([P,structural/'analyze_floors.py',b,SUITE,PRIOR],'results.json',structural)
        reproduce([P,structural/'score_stretch.py',b/'join19_stretch.csv',b/'results.json',SUITE],'stretch.json',structural)
        check(run([P,structural/'verify_join.py',b]),structural/'independent_checks.json')
        print('Ray floors, 4 joint banks, and 102 independent landmark entries passed.',flush=True)
        paths=[]
        for power in [20,24,26]:
            name=f'tile_{power}.csv';reproduce([b/'tile',2**power,47,64,32,1600],name,tile);paths.append(b/name)
        run([P,tile/'verify_tiles.py',b/'tile',b/'tile.json',*paths]);check((b/'tile.json').read_bytes(),tile/'verification.json')
        print('Aggregated tail-owner certificates, 93 small checks and 3 observed censuses passed.',flush=True)
        run([P,BASE/'forecast/forecast_widths.py',SUITE,b/'forecast.json'])
        check((b/'forecast.json').read_bytes(),BASE/'forecast/forecast.json')
        run([P,search/'hunter_audit.py',SUITE,b/'hunter.json']);check((b/'hunter.json').read_bytes(),search/'hunter_audit.json')
        run([P,search/'rsc_controls.py',SUITE,b/'rsc.json']);check((b/'rsc.json').read_bytes(),search/'rsc_controls.json')
        witness=search/'gap1586_certificate.json';anchors=BASE/'bridge/anchors.json';sample=search/'ray_sample_certificate.json'
        if full:
            witness=b/witness.name; anchors=b/anchors.name;sample=b/sample.name
            run([P,search/'gap_certificate.py',witness,'--suite',SUITE,'--build']);check(witness.read_bytes(),search/witness.name)
            run([P,BASE/'bridge/make_bridge.py',anchors]);check(anchors.read_bytes(),BASE/'bridge'/anchors.name)
            run([P,search/'targeted_rays.py',b/'hunter.json',sample,b/'sample.json','--build']);check(sample.read_bytes(),search/sample.name)
        checked=json.loads(run([P,search/'gap_certificate.py',witness,'--suite',SUITE]))
        assert checked['first_gap_start_upper']==808129786082486355062717
        run([P,search/'targeted_rays.py',b/'hunter.json',sample,b/'sample.json']);check((b/'sample.json').read_bytes(),search/'ray_sample.json')
        run([P,BASE/'bridge/verify_bridge.py',anchors,'--output',b/'bridge.json']);check((b/'bridge.json').read_bytes(),BASE/'bridge/verification.json')
        print('Forecasts, physical placements, target witness, 1,536 exact ray exclusions and 7,108 bridge anchors passed.',flush=True)
        if full: print('All three proof certificates regenerated byte-identically.',flush=True)
    print('PASS')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--full',action='store_true',help='also rebuild prime certificates using discovery helpers')
    verify(ap.parse_args().full)
