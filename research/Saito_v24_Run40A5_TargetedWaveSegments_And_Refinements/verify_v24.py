"""Verify custody and inventory, run a source-only clean replay, or build the deterministic archive."""
import argparse,hashlib,os,shutil,stat,subprocess,sys,tempfile,zipfile
from pathlib import Path
from intake import ROOT,check
from assemble import render
from lean_check import scan,build
NAME='Saito_v24_Run40A5_TargetedWaveSegments_And_Refinements'
# Enumerate product paths explicitly so an unexpected input or extra output fails the replay.
PRODUCTS={
    'w1':'PHASE_CAPS.json ORDINARY.json SOURCE_ONLY_SEAL.txt shared.json deep_by_segment.u32d.gz physical_by_shell.u32d.gz source_by_shell.u32d.gz phase_cap.u32d.gz phase_prim.u32d.gz',
    'w2':'PREOPEN_CAP_SHA256.txt RESULTS.json integer_tables.txt.gz shared.json',
    'w3':'gram_frames.json.gz t5_frames.json.gz blocks.json shared.json',
    'w3_rank':'RESULTS.json deep_segments.csv.gz million_fan_rows.u16.gz gaussian_source_caps.json',
    'gaussian_layers':'RESULTS.json medium_rows.u32d.gz',
    'phase_caps':'RESULTS.json OPENED_CHECK.json source_caps.txt.gz'}
GENERATED={'GUARD_RECEIPT.json','CROSSCHECK_R40A5_S24.json'}|{f'{k}/{p}' for k,vs in PRODUCTS.items() for p in vs.split()}
CMDS=(('w1/run.py',),('w2/run.py',),('w3/run.py',),('w3_rank/run.py',),('w3_rank/fan_phase.py',),('gaussian_layers/run.py',),
      ('phase_caps/run.py','--opened-control','w1/physical_by_shell.u32d.gz'),('guards.py',),('assemble.py',))
def digest(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def files(root):
    return sorted(p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file() and '__pycache__' not in p.parts)
def inventory():
    rows=[x.split('  ',1) for x in (ROOT/'SHA256SUMS.txt').read_text().splitlines()]
    listed={p:h for h,p in rows}
    assert len(listed)==len(rows) and set(listed)==set(files(ROOT))-{'SHA256SUMS.txt'}
    for p,h in listed.items():assert digest(ROOT/p)==h,p
    return len(listed)
def make_zip(out):
    if out.resolve().is_relative_to(ROOT):raise ValueError('Specify a ZIP path outside the source tree')
    with zipfile.ZipFile(out,'w',allowZip64=True) as z:
        for rel in files(ROOT):
            inf=zipfile.ZipInfo(NAME+'/'+rel,date_time=(1980,1,1,0,0,0));inf.create_system=3;inf.external_attr=(stat.S_IFREG|0o644)<<16
            method=zipfile.ZIP_STORED if rel.endswith('.gz') else zipfile.ZIP_DEFLATED
            z.writestr(inf,(ROOT/rel).read_bytes(),compress_type=method,compresslevel=9)
def source_paths():
    return [p for p in files(ROOT) if p.endswith(('.cpp','.hpp','.lean','.py')) or p.startswith(('forecasts/','inputs/')) or
            p in ('FORECAST_COMMITMENTS.txt','phase_caps/FORECAST.txt','phase_caps/AUXILIARY_COMMITMENT.txt')]
def fresh():
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td);sources=source_paths()
        for p in sources:
            (tmp/p).parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(ROOT/p,tmp/p)
        check(tmp);assert not (GENERATED & set(files(tmp)))
        for cmd in CMDS:
            subprocess.run([sys.executable,'-B',*cmd],cwd=tmp,env={**os.environ,'LC_ALL':'C','PYTHONOPTIMIZE':'','OPENBLAS_NUM_THREADS':'1'},check=True)
        assert set(files(tmp))-set(sources)==GENERATED,(set(files(tmp))-set(sources))^GENERATED
        for p in sorted(GENERATED):assert digest(tmp/p)==digest(ROOT/p),p
    return len(GENERATED)
def main():
    if not __debug__:raise SystemExit('Enable assertions to verify the release.')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--full',action='store_true');p.add_argument('--zip',type=Path);p.add_argument('--lean-project',type=Path)
    a=p.parse_args();check();print('Mission input and four original forecast commitments verified.',flush=True)
    n=inventory();assert render()==(ROOT/'CROSSCHECK_R40A5_S24.json').read_bytes()
    print(f'Inventory {n}/{n}. Shared receipt matches the peer key tree and checked lane data.',flush=True)
    w=scan(ROOT);print('Two Lean sources passed the direct-import, line-limit and forbidden-token checks.',flush=True)
    if a.full: print(f'Fresh source-only replay: {fresh()}/{len(GENERATED)} regenerated products byte-identical.',flush=True)
    if a.lean_project:build(a.lean_project,ROOT);print('Pinned Lean build and dependency audit passed.',flush=True)
    if a.zip:make_zip(a.zip);print('ZIP SHA-256 '+digest(a.zip),flush=True)
if __name__=='__main__':main()
