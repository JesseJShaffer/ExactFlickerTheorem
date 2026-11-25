from pathlib import Path
import concurrent.futures
import hashlib
import json
import os
import subprocess
import time

task_root = Path('/workspace/scratch/f9893c601305')
log_root = task_root / 'even_flicker_research/centered_cap_replay'
retrieved_root = task_root / 'even_flicker_research/user_shared_kernel'
source_root = log_root / 'modules'
runner = task_root / 'reciprocal_work/runtime/run_lean.py'
baseline = task_root / 'reciprocal_work/native_kernel'
for path in baseline.rglob('*'):
    if path.is_file() and (path.suffix == '.lean' or '.olean' in path.name or path.suffix == '.ilean' or path.name.endswith(('.ir', '.ir.sig'))):
        dest = source_root / path.relative_to(baseline)
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists():
            dest.symlink_to(path)
for module in ['Goldbach.Research.MURTargetSums',
               'Goldbach.Research.ProofPathChecks.PrimorialBisection',
               'Goldbach.Research.ProofPathChecks.ProgressionTargetMoments',
               'Goldbach.Research.ProofPathChecks.CenteredCompetingCap']:
    rel = Path(module.replace('.', '/') + '.lean')
    dest = source_root / rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.is_symlink():
        dest.unlink()
    dest.write_bytes((retrieved_root / rel).read_bytes())
env = os.environ.copy()
env['LEAN_PATH'] = str(source_root)
records = []

def build(module):
    path = source_root / (module.replace('.', '/') + '.lean')
    before = hashlib.sha256(path.read_bytes()).hexdigest()
    log = log_root / (module + '.compile.log')
    started = time.monotonic()
    cmd = ['python', str(runner), '-R', str(source_root), str(path),
           '-DwarningAsError=true', '-o', str(path.with_suffix('.olean'))]
    with log.open('w') as output:
        proc = subprocess.run(cmd, env=env, stdout=output, stderr=subprocess.STDOUT)
    result = dict(module=module, exit_code=proc.returncode,
                  elapsed_seconds=round(time.monotonic()-started, 2),
                  source_sha256=before,
                  source_unchanged=before == hashlib.sha256(path.read_bytes()).hexdigest(),
                  log=str(log), log_bytes=log.stat().st_size)
    print(json.dumps(result), flush=True)
    return result

first = ['Goldbach.Research.MURTargetSums',
         'Goldbach.Research.ProofPathChecks.PrimorialBisection']
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    records.extend(pool.map(build, first))
if all(r['exit_code'] == 0 for r in records):
    for module in ['Goldbach.Research.ProofPathChecks.ProgressionTargetMoments',
                   'Goldbach.Research.ProofPathChecks.CenteredCompetingCap']:
        result = build(module)
        records.append(result)
        if result['exit_code'] != 0:
            break
(log_root / 'compile_receipt.json').write_text(json.dumps(records, indent=2)+'\n')
raise SystemExit(0 if len(records) == 4 and all(r['exit_code'] == 0 for r in records) else 1)
