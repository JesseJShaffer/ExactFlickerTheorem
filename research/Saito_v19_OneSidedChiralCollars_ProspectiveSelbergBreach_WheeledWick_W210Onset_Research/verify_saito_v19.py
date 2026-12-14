"""Verify the prospective seal, post-opening controls, manifest, and canonical archive.

  python -B verify_saito_v19.py --archive /path/to/Saito_v19_..._Research.zip

A nonzero scientific acceptance result is available with --require-all-gates.
The default exit code records integrity, recomputation and the replay budget.
"""
import argparse,contextlib,hashlib,json,os,shutil,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path,PurePosixPath
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import archive
ROOT=Path(__file__).resolve().parent
def pipeline(root,original):
    import intake,seal
    intake.check()
    index=(root/'PROSPECTIVE_INPUTS.txt').read_text()
    allow=json.loads((root/'source_allowlist.json').read_bytes())
    pinned={r.split(maxsplit=1)[1].strip() for r in index.splitlines()}
    assert set.union(*(set(v) for v in allow.values()))==pinned
    for line in index.splitlines():
        h,p=line.split(maxsplit=1);assert archive.digest(root/p.strip())==h,p
    golden=(root/'FORECAST_COMMITMENTS.txt').read_text()
    with TemporaryDirectory(prefix='saito19_clean_') as tmp:
        work=Path(tmp)/archive.NAME;work.mkdir()
        # No post code, receipt, or prior physical file is copied to any prospective mount.
        seal.run(work,golden)
        assert not (work/'post').exists()
        for item in archive.files(root):
            rel=item.relative_to(root);parts=rel.parts
            if parts[0] in ('forecasts','receipts') or rel.name in ('FORECAST_COMMITMENTS.txt','SHA256SUMS.txt'):continue
            out=work/rel;out.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(item,out)
        rec=work/'receipts';rec.mkdir()
        cache=Path(tmp)/'native';cache.mkdir()
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONHASHSEED='0',TMPDIR=str(cache),OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',OMP_NUM_THREADS='1')
        def run(rel):
            proc=subprocess.run([sys.executable,'-B',str(work/rel)],cwd=work,env=env,capture_output=True,text=True)
            if proc.returncode:raise RuntimeError(rel+'\n'+proc.stdout[-2000:]+proc.stderr[-3000:])
            return proc.stdout.strip()
        print(run('post/run.py'),flush=True)
        checked=['w1_post/run.py','w2_post/run.py','w3_post/run.py','post/w6_crossing.py']
        with ThreadPoolExecutor(len(checked)) as pool:
            jobs=[pool.submit(run,rel) for rel in checked]
            for rel,job in zip(checked,jobs):
                log=job.result()
                if log:print(log[-500:],flush=True)
                print('regenerated '+rel,flush=True)
        run('post/synthesis.py')
        assert {p.name for p in rec.iterdir()}=={p.name for p in (root/'receipts').iterdir()}
        for f in sorted(rec.iterdir()):
            assert f.read_bytes()==(root/'receipts'/f.name).read_bytes(),f.name
        from transcript import make
        summary=make(work);assert summary==(root/'Saito_v19_CLEAN_REPLAY.txt').read_text()
        (work/'Saito_v19_CLEAN_REPLAY.txt').write_text(summary)
        m=archive.manifest(work)
        assert m==(root/'SHA256SUMS.txt').read_text(), 'rebuilt manifest'
        (work/'SHA256SUMS.txt').write_text(m)
        output=Path(tmp)/'rebuilt.zip';archive.pack(work,output)
        with output.open('rb') as a,original.open('rb') as b:
            while True:
                part=a.read(1<<20);assert part==b.read(1<<20),'regenerated archive byte mismatch'
                if not part:break
        ard=archive.digest(output)
        return len(m.splitlines()),len(list(rec.iterdir())),ard
def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--archive',type=Path);parser.add_argument('--inner',action='store_true',help=argparse.SUPPRESS);parser.add_argument('--require-all-gates',action='store_true');args=parser.parse_args()
    if args.inner:
        assert archive.manifest(ROOT)==(ROOT/'SHA256SUMS.txt').read_text(),'extracted manifest'
        n,r,h=pipeline(ROOT,args.archive);print(f'REBUILD {n} {r} {h}',flush=True);return
    z=args.archive or ROOT.parent/(archive.NAME+'.zip')
    if not z.exists():parser.error('Provide the original ZIP using --archive to compare the rebuilt bytes.')
    z=z.resolve();start=time.monotonic()
    with TemporaryDirectory(prefix='saito19_fresh_extract_') as td:
        with ZipFile(z) as src:
            names=src.namelist();assert len(names)==len(set(names))
            for s in names:
                p=PurePosixPath(s);assert not p.is_absolute() and '..' not in p.parts and p.parts[0]==archive.NAME
            src.extractall(td)
        root=Path(td)/archive.NAME
        cmd=[sys.executable,'-B',str(root/'verify_saito_v19.py'),'--inner','--archive',str(z)]
        with subprocess.Popen(cmd,cwd=root,stdout=subprocess.PIPE,text=True) as proc:
            last=''
            for line in proc.stdout:
                print(line,end='',flush=True);last=line.strip()
            assert proc.wait()==0,'inner verification'
        status,n,r,h=last.split()
        assert status=='REBUILD' and archive.digest(z)==h,'canonical ZIP SHA mismatch'
        precision=json.loads((root/'receipts/gate_evidence.json').read_bytes())['priority_precision']
        runtime=time.monotonic()-start
        print(f'CHECKSUMS {n}/{n}; RECEIPTS {r}/{r}; ZIP byte-identical; SHA256 {h}',flush=True)
        print('G-V19-1 PASS; G-V19-2 PASS; G-V19-3 '+('PASS' if precision['met'] else 'NOT MET')+'; G-V19-4 PASS; G-V19-5 PASS',flush=True)
        print(f'G-V19-6 {"PASS" if runtime<=600 else "NOT MET"}; elapsed {runtime:.2f}s; limit 600s',flush=True)
        if runtime>600 or (args.require_all_gates and not precision['met']):raise SystemExit(1)
if __name__=='__main__':main()
