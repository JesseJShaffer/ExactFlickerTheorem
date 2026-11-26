"""Record narrow compilation, all-public axiom audit, and kernel replay."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys

BASE = Path(__file__).resolve().parents[1]
MODULE = 'MURClosure.VetoCreditBudget'
source = BASE / 'MURClosure/VetoCreditBudget.lean'
spec = importlib.util.spec_from_file_location('prior_verifier', BASE / 'delivery_support/verify.py')
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
clean = v.strip_comments_and_strings(source.read_text())
forbidden = v.FORBIDDEN_TOKENS | {'omega', 'bv_decide', 'sorryAx', 'ofReduceBool', 'trustCompiler'}
hits = sorted(set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", clean)) & forbidden)
assert not hits, hits
assert 'set_option autoImplicit false' in clean
assert not re.search(r'set_option\s+(?:maxRecDepth|maxHeartbeats)', clean)
names = re.findall(r'^theorem\s+(\w+)', clean, re.M)
audit = BASE / 'Verification/VetoCreditBudgetAudit.lean'
audit.write_text('import ' + MODULE + '\n\n' + '\n'.join(
    '#print axioms FiveUP.MUR.ReciprocalCofactor.' + n for n in names) + '\n')
env = dict(os.environ)
env['LEAN_PATH'] = str(BASE / 'native_kernel')
runner = [sys.executable, str(BASE / 'runtime/run_lean.py')]
commands = [
    ('compile', runner + [str(source), '-o', str(source.with_suffix('.olean')), '-DwarningAsError=true']),
    ('axioms', runner + [str(audit), '-DwarningAsError=true']),
    ('kernel', runner + ['leanchecker', '-v', MODULE]),
]
results = {}
for phase, command in commands:
    log = BASE / ('Verification/VetoCreditBudget_' + phase + '.log')
    result = subprocess.run(command, cwd=BASE, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_text(result.stdout)
    results[phase] = {'exit_code': result.returncode, 'log': str(log.relative_to(BASE))}
    print(json.dumps({'phase': phase, **results[phase]}), flush=True)
    if result.returncode:
        print(result.stdout, flush=True)
        raise SystemExit(result.returncode)
axiom_log = (BASE / results['axioms']['log']).read_text()
audited = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", axiom_log, re.S)
assert len(audited) == len(names), (len(audited), len(names))
axiom_map = {name: [s.strip() for s in raw.split(',') if s.strip()] for name, raw in audited}
assert set(axiom_map) == {'FiveUP.MUR.ReciprocalCofactor.' + n for n in names}
dependencies = {a for values in axiom_map.values() for a in values}
assert dependencies <= v.ALLOWED_AXIOMS, dependencies
receipt = {
    'module': MODULE, 'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
    'public_theorem_count': len(names), 'theorems': names,
    'warningAsError': True, 'verification': results,
    'audit_source': str(audit.relative_to(BASE)), 'axiom_audit': axiom_map,
    'axioms': sorted(dependencies), 'all_public_theorems_audited': True,
    'new_source_forbidden_identifiers': hits, 'resource_overrides': [],
    'full_square_cutoff': True, 'cofactor_rank_restriction': False,
    'positive_margin_asserted': False, 'native_sources_modified': False,
    'scope': 'Grouped-veto single-source floors and tighter grouped pair ceilings feed the disjoint first-source union, preserve every prior fixed-bank cap, and supply the full physical owner and native selected-stage promotion receivers.',
    'remaining_quantitative_obligation': 'The grouped block is explicit and cannot weaken the old fixed-bank estimates. The remaining quantitative obligation is the strict prescribed-target margin; arbitrary-Q monotonicity and a positive all-target margin are not claimed.'
}
(BASE / 'Verification/VetoCreditBudgetVerification.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'module': MODULE, 'source_sha256': receipt['source_sha256'],
    'public_theorem_count': len(names), 'axioms': sorted(dependencies), 'status': 'passed'}))
