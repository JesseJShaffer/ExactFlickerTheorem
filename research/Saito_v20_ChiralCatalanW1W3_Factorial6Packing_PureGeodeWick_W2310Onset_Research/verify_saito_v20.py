"""Rebuild the release from extracted sources and verify exact byte identity."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from zipfile import ZipFile
from tempfile import TemporaryDirectory
import argparse,json,os,shutil,subprocess,sys,time
from archive import NAME,digest,manifest,pack
from intake import verify
import seal
ROOT=Path(__file__).resolve().parent
def record_intake(parent):
    v=verify(parent);v.pop('parent_rechecked')
    (ROOT/'receipts/intake.json').write_text(json.dumps(v,sort_keys=True,separators=(',',':'))+'\n')
def regenerate(parent):
    old=(ROOT/'FORECAST_COMMITMENTS.txt').read_bytes()
    for dirname in ('receipts','forecasts'):
        dest=ROOT/dirname
        for p in dest.glob('*.json'):p.unlink()
    (ROOT/'FORECAST_COMMITMENTS.txt').unlink()
    record_intake(parent)
    print('Starting four source-only rooms',flush=True)
    seal.run(ROOT);assert (ROOT/'FORECAST_COMMITMENTS.txt').read_bytes()==old
    print('All eight reconstructed original forecasts committed; opening post suites',flush=True)
    from post.wheels import main as wheels
    start=time.monotonic();high_seconds=wheels();all_w4=time.monotonic()-start
    def launch(args):
        env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1',PYTHONPATH=str(ROOT),PYTHONINTMAXSTRDIGITS='0')
        subprocess.run(['/usr/bin/python3','-B']+args,cwd=ROOT,env=env,check=True)
    with ThreadPoolExecutor(4) as pool:
        for job in [pool.submit(launch,args) for args in (['-m','w1_post.run'],['-m','w2_post.check'],['w3_post/audit.py'],['-m','post.flicker'],['-m','post.rounding'])]:job.result()
    launch(['-m','post.signature_grid'])
    launch(['-m','post.hq'])
    from static import run as static_check
    from transcript import run as transcript
    static_check();transcript()
    print(f'W2310 physical {high_seconds:.3f}s; complete W4 {all_w4:.3f}s',flush=True)
    return all_w4
def main():
    p=argparse.ArgumentParser();p.add_argument('--archive',type=Path);p.add_argument('--parent',type=Path);p.add_argument('--regenerate',action='store_true');p.add_argument('--integrity-only',action='store_true');p.add_argument('--timing-output',type=Path)
    a=p.parse_args()
    parent=a.parent.resolve() if a.parent else None
    if a.regenerate:
        t=regenerate(parent)
        if a.timing_output:a.timing_output.write_text(str(t))
        return
    if a.integrity_only:
        assert manifest(ROOT)==(ROOT/'SHA256SUMS.txt').read_text()
        print('Every manifest entry verified.');return
    if not a.archive:p.error('supply --archive PATH for a fresh replay')
    start=time.monotonic();source=a.archive.resolve()
    with TemporaryDirectory() as folder:
        td=Path(folder)
        with ZipFile(source) as z:
            names=z.namelist()
            assert len(names)==len(set(names)) and all(n.startswith(NAME+'/') and '..' not in Path(n).parts for n in names)
            z.extractall(td)
        fresh=td/NAME;expected=(fresh/'SHA256SUMS.txt').read_text()
        assert manifest(fresh)==expected
        timing=td/'w4_seconds'
        cmd=[sys.executable,'-B',str(fresh/'verify_saito_v20.py'),'--regenerate','--timing-output',str(timing)]
        if parent:cmd+=['--parent',str(parent)]
        cache=td/'scratch';cache.mkdir()
        subprocess.run(cmd,cwd=fresh,env=dict(os.environ,TMPDIR=str(cache)),check=True)
        actual=manifest(fresh)
        if actual!=expected:
            af=set(actual.splitlines());ef=set(expected.splitlines())
            raise ValueError('regenerated manifest differs: '+str(sorted(ef-af)[:20])+' '+str(sorted(af-ef)[:20]))
        (fresh/'SHA256SUMS.txt').write_text(actual)
        rebuilt=td/'rebuilt.zip';pack(fresh,rebuilt)
        assert rebuilt.read_bytes()==source.read_bytes()
        total=time.monotonic()-start;wt=float(timing.read_text())
        print('BYTE-IDENTICAL ZIP | '+digest(rebuilt),flush=True)
        print('SHA256SUMS | '+str(len(expected.splitlines()))+'/'+str(len(expected.splitlines())),flush=True)
        print(f'Complete W4 {wt:.3f}s / 90s; full replay {total:.3f}s / 600s',flush=True)
        if wt>=90 or total>600:raise SystemExit(2)
if __name__=='__main__':main()
