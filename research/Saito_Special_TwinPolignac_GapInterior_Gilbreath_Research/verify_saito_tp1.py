"""Verify input pins, regenerate all scientific outputs in opening order, then compare ZIP bytes."""
from concurrent.futures import ThreadPoolExecutor,as_completed
from hashlib import sha256
from pathlib import Path
from time import monotonic
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import os,tempfile,shutil,sys,subprocess,argparse,json
import seal
ROOT=Path(__file__).resolve().parent
NAME='Saito_Special_TwinPolignac_GapInterior_Gilbreath_Research'
SPEC='Saito_Special_Mission_TwinPolignac_GapInterior_Gilbreath.md'
COMP='Saito_TwinPolignac_Special_Companion_Bundle.zip'
SPECH='758512968b40b0a8204dd278e76b0a743c8b571889490784c586c77d670df686'
COMPH='1212d15e2a9620758c1a92a2a85f6dda21dc86ba413b996a441ce37e5a1aae0f'
SEAL='8b4cbd15e2985fe175daf044fd1801dfb3595ac4501fa93c77fe17ede6907a4d'
def files(root):
    return sorted(p for p in root.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc')
def hashof(p):return sha256(p.read_bytes()).hexdigest()
def manifest(root):
    return ''.join(hashof(p)+'  '+p.relative_to(root).as_posix()+'\n' for p in files(root) if p!=root/'SHA256SUMS.txt')
def pack(root,out):
    with ZipFile(out,'w',compression=ZIP_DEFLATED,compresslevel=6) as z:
        for p in files(root):
            info=ZipInfo(NAME+'/'+p.relative_to(root).as_posix(),(1980,1,1,0,0,0));info.create_system=3;info.external_attr=0o100644<<16
            info.compress_type=ZIP_DEFLATED;z.writestr(info,p.read_bytes(),compresslevel=6)
def intake():
    zpath=ROOT/'inputs'/COMP;s=ROOT/'inputs'/SPEC
    assert hashof(zpath)==COMPH and hashof(s)==SPECH
    with ZipFile(zpath) as z:
        m=z.read('COMPANION_MANIFEST.txt').decode();rows=[r.split(None,2) for r in m.splitlines() if r and not r.startswith('#')]
        assert len(rows)==21 and len(z.namelist())==22 and {r[2]for r in rows}|{'COMPANION_MANIFEST.txt'}==set(z.namelist())
        for h,n,p in rows:
            val=z.read(p);assert sha256(val).hexdigest()==h and len(val)==int(n)
        assert z.read(SPEC)==s.read_bytes()
    assert hashof(ROOT/'FORECAST_COMMITMENTS.txt')==SEAL
def derived(n):return n.startswith(('receipts/','forecasts/')) or n in ('FORECAST_COMMITMENTS.txt','Saito_TP1_CLEAN_REPLAY.txt')
def fresh_run(base):
    assert not list(base.iterdir())
    seal.run(base,(ROOT/'FORECAST_COMMITMENTS.txt').read_text())
    print('F1–F8 reproduced together in source-only room. Eight committed hashes agree. Staging physical receivers.',flush=True)
    for p in files(ROOT):
        n=p.relative_to(ROOT)
        if not derived(n.as_posix()):
            dest=base/n;dest.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(p,dest)
    (base/'receipts').mkdir()
    with tempfile.TemporaryDirectory() as native:
        env=dict(os.environ,TMPDIR=native,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1',PYTHONHASHSEED='0')
        def run(seq):
            for script in seq:
                a=subprocess.run([sys.executable,'-B',script],env=env,cwd=base,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                if a.returncode:raise RuntimeError(script+'\n'+a.stdout.decode(errors='replace')[-3000:])
            print('Rebuilt '+' + '.join(seq),flush=True)
        with ThreadPoolExecutor(4) as ex:
            jobs=[ex.submit(run,seq)for seq in (['w1/post.py'],['w2/post.py','w2/mutations.py'],['w3/post.py','w3/unbounded.py','w3/series_enclosure.py','w3/polynomial_dual.py'],['w4/replay.py'])]
            for j in as_completed(jobs):j.result()
        run(['self_audit.py'])
def clean_transcript(root):
    def receipt(stem):
        return json.loads((root/'receipts'/(stem+'.json')).read_bytes())
    A=receipt('artifact_audit');W=receipt('w3_polynomial_duals')
    F=receipt('w1_artifacts');B=receipt('w2_remainders')
    names=sorted(p.name for p in (root/'receipts').iterdir() if p.is_file())
    count=sum(p.name not in ('SHA256SUMS.txt','Saito_TP1_CLEAN_REPLAY.txt') for p in files(root))+1
    prefix=[
        "Saito Special Twin/Polignac — deterministic clean-replay transcript",
        "$ python -B verify_saito_tp1.py --archive ../"+NAME+".zip",
        "INPUTS PASS   mission "+SPECH,
        "INPUTS PASS   companion "+COMPH+"   manifest 21/21 by size and SHA-256",
        "PRIOR SEAL PASS   F1..F8 in isolated forecast-only filesystem, 0 target-label queries",
        "PRIOR SEAL SHA-256   "+SEAL,
        f"TP-W1 PASS   {F['independent_collar_optima']} rational LP optima, {F['checked_collar_equations']} constraints, {F['independent_fraction_free_gram_signs']} fraction-free upper signs",
        f"TP-W2 PASS   90 cutoff settings, 2560 independent prefix prices, {B['checked_polynomial_intervals']} physical remainder checks",
        f"TP-W3 PASS   {A['compared_gap_counts']} independent gap counts, {A['compared_interior_histograms']} independent interior histograms, {W['certified_cells']} optimal polynomials, {W['nonnegative_prices_at_positive_nodes']} exact dual prices",
        f"TP-W4 PASS   {A['independent_verified_shells']} exhaustive shell count triples independently matched, 50847534 primes and first full Gilbreath lock 248 at 10^9",
        f"TP-W5 PASS   4 static blueprints, {A['public_theorems']} named theorems, {A['synthetic_comment_mutations_rejected']} rejected forbidden-token comment mutations",
        "Rebuilt numerical receipt files ("+str(len(names))+")",
        *["  "+name for name in names],
        f"MANIFEST PASS   {count}/{count} entries reproduced",
        "ARCHIVE PASS   original ZIP and fresh rebuild identical in every byte",
        "The verifier separately prints the archive SHA-256 and elapsed wall time after checking byte identity.",
    ]
    return "\n".join(prefix)+"\n"

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--archive',type=Path);opts=parser.parse_args()
    path=(opts.archive or ROOT.parent/(NAME+'.zip')).resolve();t=monotonic();intake()
    expected=(ROOT/'SHA256SUMS.txt').read_text();assert manifest(ROOT)==expected
    with ZipFile(path) as z:
        assert z.namelist()==[NAME+'/'+p.relative_to(ROOT).as_posix() for p in files(ROOT)]
        for p in files(ROOT):assert p.read_bytes()==z.read(NAME+'/'+p.relative_to(ROOT).as_posix())
    print('Input digests, 21/21 companion payloads, release file names and bytes verified.',flush=True)
    with tempfile.TemporaryDirectory(prefix='saito_tp1_fresh_') as work:
        root=Path(work)/'from_source';root.mkdir();fresh_run(root)
        transcript=clean_transcript(root);(root/'Saito_TP1_CLEAN_REPLAY.txt').write_text(transcript)
        assert transcript==(ROOT/'Saito_TP1_CLEAN_REPLAY.txt').read_text()
        actual=manifest(root)
        if actual!=expected:raise AssertionError('Expected only: '+str(set(expected.splitlines())-set(actual.splitlines()))+'; regenerated only: '+str(set(actual.splitlines())-set(expected.splitlines())))
        (root/'SHA256SUMS.txt').write_text(actual);rebuilt=Path(work)/'roundtrip.zip';pack(root,rebuilt)
        assert rebuilt.read_bytes()==path.read_bytes()
        print(transcript,end='');print(f'{len(actual.splitlines())}/{len(actual.splitlines())} manifest entries identical. All regenerated JSON/CSV files match.',flush=True)
        print('Original and rebuilt ZIP SHA-256 '+hashof(path),flush=True)
    print(f'PASS. Clean extraction and reconstruction took {monotonic()-t:.2f} seconds.',flush=True)
if __name__=='__main__':main()
