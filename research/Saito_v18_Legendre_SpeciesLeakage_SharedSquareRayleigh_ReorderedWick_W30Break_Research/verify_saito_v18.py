"""Rebuild a v18 release from a fresh extraction, with the post-opening programs staged after the seal."""
from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
from time import monotonic
from zipfile import ZipFile
import argparse,os,shutil,subprocess,sys,tempfile
import archive,hygiene,intake,prospective
ROOT=Path(__file__).resolve().parent
def derived(n):
    return n.startswith(('forecasts/','receipts/','selberg_w2/primal_extra/bounds/')) or n=='FORECAST_COMMITMENTS.txt'
def build_numerics(fresh,tmp):
    assert not list(fresh.iterdir())
    prospective.run(fresh)
    print('F1–F8 reproduced in isolated source-only room; 8/8 commitments agree. Post-opening sources now staged.',flush=True)
    for p in archive.files(ROOT):
        n=p.relative_to(ROOT)
        if not derived(n.as_posix()):
            dest=fresh/n;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,dest)
    env=dict(os.environ,TMPDIR=str(tmp),PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1')
    def lane(script):
        a=subprocess.run([sys.executable,'-B',script],cwd=fresh,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if a.returncode:raise RuntimeError(script+'\n'+a.stdout.decode(errors='replace')[-10000:])
        print('Rebuilt '+script,flush=True)
    with ThreadPoolExecutor(6) as ex:
        tasks=[ex.submit(lane,s) for s in (
            'wheel_w4/census18.py','species_w1/replay.py','selberg_w2/post/replay.py','wick_w3/replay.py',
            'wheel_w4/packing.py','wheel_w4/target_control.py')]
        for result in as_completed(tasks):result.result()
    lane('self_audit.py')
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--archive',type=Path);args=ap.parse_args()
    original=(args.archive or ROOT.parent/(archive.NAME+'.zip')).resolve()
    t=monotonic()
    assert intake.check()==26 and len(hygiene.check())==4
    expected=(ROOT/'SHA256SUMS.txt').read_text()
    assert archive.manifest(ROOT)==expected,'intake file mismatch'
    with ZipFile(original) as z:
        names=[archive.NAME+'/'+p.relative_to(ROOT).as_posix() for p in archive.files(ROOT)]
        assert names==z.namelist()
        for f,n in zip(archive.files(ROOT),names):assert z.read(n)==f.read_bytes(),n
    print('Inputs PASS: 26/26 companion entries; original parent anchors match; all distributed files match the source ZIP.',flush=True)
    with tempfile.TemporaryDirectory(prefix='saito18_clean_') as td:
        temp=Path(td);fresh=temp/'build';fresh.mkdir();tmp=temp/'native';tmp.mkdir()
        build_numerics(fresh,tmp)
        regenerated=archive.manifest(fresh)
        if expected!=regenerated:
            missing=set(expected.splitlines())-set(regenerated.splitlines())
            extra=set(regenerated.splitlines())-set(expected.splitlines())
            raise AssertionError('Missing or different: '+str(sorted(missing)[:30])+'; unexpected: '+str(sorted(extra)[:30]))
        repack=temp/'repacked.zip';archive.pack(fresh,repack)
        assert archive.digest(original)==archive.digest(repack)
        print('Manifest identical: '+str(len(expected.splitlines()))+' / '+str(len(expected.splitlines()))+' SHA256SUMS entries',flush=True)
        print('Byte-identical ZIP SHA-256 '+archive.digest(original),flush=True)
    elapsed=monotonic()-t
    print(f'Clean replay wall time {elapsed:.2f} seconds; budget 600 seconds.',flush=True)
    assert elapsed<=600,'runtime budget exceeded'
    print('PASS clean extraction, numerical regeneration, mutation checks, static blueprints and byte-identical repack.',flush=True)
if __name__=='__main__':main()
