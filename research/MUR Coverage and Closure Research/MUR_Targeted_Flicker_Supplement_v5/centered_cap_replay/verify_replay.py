from pathlib import Path
import concurrent.futures
import json
import os
import re
import subprocess
import time

root = Path('/workspace/scratch/f9893c601305')
logs = root / 'even_flicker_research/centered_cap_replay'
modules = logs / 'modules'
runner = root / 'reciprocal_work/runtime/run_lean.py'
env = os.environ.copy()
env['LEAN_PATH'] = str(modules)

def check(module):
    path = logs / (module + '.kernel.log')
    started = time.monotonic()
    with path.open('w') as output:
        proc = subprocess.run(['python', str(runner), 'leanchecker', '-v', module],
                              env=env, stdout=output, stderr=subprocess.STDOUT)
    result = dict(module=module, exit_code=proc.returncode,
                  elapsed_seconds=round(time.monotonic()-started, 2), log=str(path))
    print(json.dumps(result), flush=True)
    return result

audit_log = logs / 'principal_axioms.log'
with audit_log.open('w') as output:
    audit = subprocess.run(['python', str(runner), '-R', str(modules),
                            str(modules / 'CenteredCapAudit.lean'),
                            '-DwarningAsError=true', '-o', str(modules / 'CenteredCapAudit.olean')],
                           env=env, stdout=output, stderr=subprocess.STDOUT)
text = audit_log.read_text()
lists = re.findall(r'depends on axioms:\s*\[(.*?)\]', text, re.S)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
found = {a.strip() for block in lists for a in block.split(',') if a.strip()}
audit_record = dict(exit_code=audit.returncode, theorem_count=len(lists),
                    axioms=sorted(found), only_standard_foundations=found <= allowed,
                    log=str(audit_log))
print(json.dumps(audit_record), flush=True)
names = ['Goldbach.Research.MURTargetSums',
         'Goldbach.Research.ProofPathChecks.PrimorialBisection',
         'Goldbach.Research.ProofPathChecks.ProgressionTargetMoments',
         'Goldbach.Research.ProofPathChecks.CenteredCompetingCap']
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    kernel = list(pool.map(check, names))
receipt = dict(principal_axioms=audit_record, independent_kernel_replay=kernel)
(logs / 'verification_receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
raise SystemExit(0 if audit.returncode == 0 and len(lists) == 14 and found <= allowed
                 and all(x['exit_code'] == 0 for x in kernel) else 1)
