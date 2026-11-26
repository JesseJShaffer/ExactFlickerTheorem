"""Narrow replay and full public-declaration audit of the native upper-bank Cayley escape adapter."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys

BASE = Path(__file__).resolve().parents[1]
MODULE = 'MURClosure.NativeCayleyEscape'
source = BASE / 'MURClosure/NativeCayleyEscape.lean'
spec = importlib.util.spec_from_file_location('prior_verifier', BASE / 'delivery_support/verify.py')
verifier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(verifier)
clean = verifier.strip_comments_and_strings(source.read_text())
forbidden = verifier.FORBIDDEN_TOKENS | {'omega', 'bv_decide', 'sorryAx', 'ofReduceBool', 'trustCompiler'}
hits = sorted(set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", clean)) & forbidden)
assert not hits, hits
assert 'set_option autoImplicit false' in clean
assert not re.search(r'set_option\s+(?:maxRecDepth|maxHeartbeats)', clean)
names = re.findall(r'^theorem\s+(\w+)', clean, re.M)
audit = BASE / 'Verification/NativeCayleyEscapeAudit.lean'
audit.write_text('import ' + MODULE + '\n\n' + '\n'.join(
    '#print axioms FiveUP.MUR.ReciprocalCofactor.' + name for name in names) + '\n')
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
    log = BASE / ('Verification/NativeCayleyEscape_' + phase + '.log')
    result = subprocess.run(command, cwd=BASE, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_text(result.stdout)
    results[phase] = {'exit_code': result.returncode, 'log': str(log.relative_to(BASE))}
    print(json.dumps({'phase': phase, **results[phase]}), flush=True)
    if result.returncode:
        print(result.stdout, flush=True)
        raise SystemExit(result.returncode)
axiom_log = (BASE / results['axioms']['log']).read_text()
audited = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", axiom_log, re.S)
assert len(audited) == len(names)
axiom_map = {name: [s.strip() for s in raw.split(',') if s.strip()] for name, raw in audited}
assert set(axiom_map) == {'FiveUP.MUR.ReciprocalCofactor.' + name for name in names}
dependencies = {a for values in axiom_map.values() for a in values}
assert dependencies <= verifier.ALLOWED_AXIOMS, dependencies
receipt = {
    'module': MODULE, 'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
    'public_theorem_count': len(names), 'theorems': names,
    'warningAsError': True, 'verification': results,
    'audit_source': str(audit.relative_to(BASE)), 'axiom_audit': axiom_map,
    'axioms': sorted(dependencies), 'all_public_theorems_audited': True,
    'new_source_forbidden_identifiers': hits, 'resource_overrides': [],
    'native_sources_modified': False,
    'physical_carrier': 'Image of the actual native prime bank [M+1,2M-3] under g -> g-M; the obstruction catalog is exactly its reflected-nonprime filter.',
    'native_definition_reused': 'FiveUP.MUR.ReciprocalCofactor.murUpperPrimeBank and native frameWinners',
    'energy_interpretation': 'Actual upper-radius bank versus its complete reflected-nonprime catalog; common sentinels 0 and M-2 are outside the counted bank.',
    'positive_margin_asserted': False,
    'scale_condition': 'Position alone does not identify the midpoint across different frames. M is retained in every position/recovery theorem.',
    'scope': 'Exact native radius membership, prime-supply cardinality, complete obstruction identification, and a conditional actual native winner from the explicit strict energy comparison.',
}
(BASE / 'Verification/NativeCayleyEscapeVerification.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'module': MODULE, 'source_sha256': receipt['source_sha256'],
                  'public_theorem_count': len(names), 'axioms': sorted(dependencies), 'status': 'passed'}))
