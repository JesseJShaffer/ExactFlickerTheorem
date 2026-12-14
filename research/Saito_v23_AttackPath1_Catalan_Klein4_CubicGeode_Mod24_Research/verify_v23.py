"""Run integrity verification; --full regenerates receipts in a fresh, source-only directory."""
import argparse,ast,gzip,hashlib,io,json,os,re,shutil,stat,subprocess,sys,tempfile
from decimal import Decimal
from pathlib import Path
from zipfile import ZIP_DEFLATED,ZipFile,ZipInfo
from intake import ROOT,check,digest,manifest
from assemble import render

NAME='Saito_v23_AttackPath1_Catalan_Klein4_CubicGeode_Mod24_Research'
GENERATED=('w1/PREOPEN_CAP_SHA256.txt','w1/shared.json','w1/RESULTS.json','w1/weighted_integer_tables.txt.gz',
 'w2_rank/rank_by_shell.u16.gz','w2_rank/klein4_rank7_horizon.json','w2_rank/rank_horizon.json',
 'w2_phase/results.json','w3/receipt.json','w3/crosscheck.json','w3/t5_frames.json.gz',
 'GUARD_RECEIPT.json','CROSSCHECK_R40A_S23.json')
def files(base):
    return sorted(p.relative_to(base).as_posix() for p in base.rglob('*') if p.is_file() and '__pycache__' not in p.parts)
def inventory():
    entries=manifest((ROOT/'SHA256SUMS.txt').read_bytes())
    assert set(entries)==set(files(ROOT))-{'SHA256SUMS.txt'}
    for name,h in entries.items():assert digest((ROOT/name).read_bytes())==h,name
    return len(entries)
def scan():
    for name in files(ROOT):
        if name.endswith('.py') and name!='verify_v23.py':
            nodes=ast.walk(ast.parse((ROOT/name).read_bytes()))
            assert not any(isinstance(n,ast.Constant) and isinstance(n.value,float) or isinstance(n,ast.Name) and n.id=='float' for n in nodes),name
        if name.endswith('.cpp'):
            assert not re.search(r'\b(float|double)\b',(ROOT/name).read_text()),name
    forbidden=r'\b(sorry|admit|grind|omega|lia|(?:native_|bv_)?decide|axiom|maxRecDepth|maxHeartbeats)\b|[ℝℂ]|^import |^public import Mathlib$|^public import Mathlib\.(Data\.(Real|Complex)|Analysis)\b'
    layouts=[]
    for path in sorted((ROOT/'blueprints').glob('*.lean')):
        s=path.read_text();n=len(s.splitlines())
        assert n<180 and not re.search(forbidden,s,re.M),path
        assert s.startswith('module\n') and 'set_option autoImplicit false' in s and '@[expose] public section' in s
        layouts.append((path.name,n))
    assert len(layouts)==3
    return layouts
def make_zip(path):
    with ZipFile(path,'w',compression=ZIP_DEFLATED,compresslevel=9) as out:
        for rel in files(ROOT):
            info=ZipInfo(NAME+'/'+rel,date_time=(1980,1,1,0,0,0))
            info.create_system=3;info.external_attr=(stat.S_IFREG|0o644)<<16
            out.writestr(info,(ROOT/rel).read_bytes(),compress_type=ZIP_DEFLATED,compresslevel=9)
def fresh():
    with tempfile.TemporaryDirectory() as td:
        base=Path(td)
        sources=[p for p in files(ROOT) if p.endswith(('.py','.cpp','.lean')) or p.startswith(('forecasts/','inputs/')) or p=='FORECAST_COMMITMENTS.txt']
        for rel in sources:
            path=base/rel;path.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/rel,path)
        check(base)
        assert not any((base/r).exists() for r in GENERATED)
        for seq in (('w1/run.py',),('w2_rank/run.py','--write','--threads','2'),('w2_phase/run.py',),('w3/run.py',),('guards.py',),('assemble.py',)):
            subprocess.run([sys.executable,'-B',*seq],cwd=base,check=True,env={**os.environ,'PYTHONDONTWRITEBYTECODE':'1','LC_ALL':'C'})
        rebuilt=set(files(base))-set(sources);assert rebuilt==set(GENERATED),(rebuilt^set(GENERATED))
        for rel in GENERATED:
            assert (base/rel).read_bytes()==(ROOT/rel).read_bytes(),rel
    return len(GENERATED)
def lean_command(project):
    lake=shutil.which('lake')
    if not lake:raise SystemExit('Pinned Lake/Lean environment unavailable')
    env=[lake,'-d',str(Path(project).resolve()),'env','lean']
    version=subprocess.check_output([*env,'--version'],text=True)
    if not re.search(r'\b4\.36\.0\b',version):raise SystemExit('Expected pinned Lean 4.36.0, found '+version.strip())
    for file in sorted((ROOT/'blueprints').glob('*.lean')):
        subprocess.run([*env,'-DwarningAsError=true',str(file)],check=True)
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--full',action='store_true');p.add_argument('--zip',type=Path);p.add_argument('--lean-project',metavar='PATH')
    args=p.parse_args()
    check();print('Input 25/25 and four sealed forecasts verified.',flush=True)
    n=inventory();layouts=scan()
    assert render()==(ROOT/'CROSSCHECK_R40A_S23.json').read_bytes()
    print(f'Inventory {n}/{n}; peer key tree and exact receipt serialization verified.',flush=True)
    print('Blueprints (static): '+', '.join(f'{s} {k}L' for s,k in layouts)+'.',flush=True)
    if args.full:print(f'Fresh source-only replay: {fresh()}/{len(GENERATED)} generated data files byte-identical.',flush=True)
    if args.lean_project:lean_command(args.lean_project)
    if args.zip:
        if args.zip.resolve().is_relative_to(ROOT):raise SystemExit('Specify an archive path outside the package.')
        make_zip(args.zip);print('ZIP SHA-256 '+digest(args.zip.read_bytes()),flush=True)
if __name__=='__main__':main()
