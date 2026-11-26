"""Recheck the new module and preserve actual compiler/audit/replay evidence."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess

BASE = Path('/workspace/scratch/f9893c601305/reciprocal_work')
MODULE = 'MURClosure.AnchoredCosetBisection'
SOURCE = BASE / 'MURClosure/AnchoredCosetBisection.lean'
VERIFY = BASE / 'Verification'
PREFIX = 'FiveUP.MUR.ReciprocalCofactor.'
text = SOURCE.read_text()
names = re.findall(r'^theorem\s+([A-Za-z_][A-Za-z0-9_]*)', text, re.M)
assert len(names) == len(set(names)) == 25
forbidden = {'sorry', 'admit', 'decide', 'native_decide', 'omega', 'bv_decide',
             'axiom', 'sorryAx', 'ofReduceBool', 'trustCompiler'}
hits = sorted(set(re.findall(r'[A-Za-z_][A-Za-z0-9_\x27]*', text)) & forbidden)
assert not hits, hits
assert 'set_option autoImplicit false' in text
assert not re.search(r'set_option\s+(maxHeartbeats|maxRecDepth)', text)
audit = VERIFY / 'AnchoredCosetBisectionAudit.lean'
audit.write_text('import ' + MODULE + '\n\nset_option autoImplicit false\n\n' +
                 ''.join('#print axioms ' + PREFIX + name + '\n' for name in names))
env = os.environ.copy()
env['LEAN_PATH'] = str(BASE / 'native_kernel')
runner = ['python', str(BASE / 'runtime/run_lean.py')]
commands = {
    'compile': [str(SOURCE), '-DwarningAsError=true', '-o', str(SOURCE.with_suffix('.olean'))],
    'axioms': [str(audit), '-DwarningAsError=true'],
    'kernel': ['leanchecker', '-v', MODULE],
}
checks = {}
for label, command in commands.items():
    result = subprocess.run(runner + command, env=env, capture_output=True, text=True)
    log = VERIFY / ('AnchoredCosetBisection_' + label + '.log')
    log.write_text(result.stdout + result.stderr)
    checks[label] = {'exit_code': result.returncode, 'log': log.relative_to(BASE).as_posix()}
    assert result.returncode == 0, log.read_text()
    assert not re.search(r'\b(error|warning):', log.read_text()), log.read_text()
    print(label + ': exit 0', flush=True)
audited = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",
                    (BASE / checks['axioms']['log']).read_text(), re.S)
assert len(audited) == len(names)
assert {row[0] for row in audited} == {PREFIX + name for name in names}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
axioms = {}
for name, raw in audited:
    dependencies = [a.strip() for a in raw.split(',') if a.strip()]
    assert set(dependencies) <= allowed, (name, dependencies)
    axioms[name] = dependencies
assert 'replaying ' + MODULE in (BASE / checks['kernel']['log']).read_text()
receipt = {
    'module': MODULE,
    'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    'public_theorem_count': len(names), 'theorems': names,
    'warningAsError': True, 'verification': checks,
    'audit_source': audit.relative_to(BASE).as_posix(),
    'all_public_theorems_audited': True, 'axiom_audit': axioms,
    'axioms': sorted(set().union(*(set(a) for a in axioms.values()))),
    'new_source_forbidden_identifiers': hits,
    'resource_overrides': [], 'native_sources_modified': False,
    'scope': 'Exact anchored prefix/tail periodic count transport, native full-rank owner rows, collision clocks, and lcm intersection patterns. No prime periodicity, changing-owner transport, or global positive margin is asserted.',
    'anchor_scope': 'The anchor H is arbitrary and preserved exactly; no finite-prefix cutoff is reduced or replaced.',
    'remaining_quantitative_obligation': 'Control actual donor/prime supply and newly activated or reclassified owner rows across stages; the periodic discrepancy bound alone does not prove a strict global surplus.',
}
path = VERIFY / 'AnchoredCosetBisectionVerification.json'
path.write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'receipt': str(path), 'source_sha256': receipt['source_sha256'],
                  'public_theorems': len(names)}, indent=2))
