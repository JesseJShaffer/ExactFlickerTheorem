"""Check the selected discrete frame and rational-energy module."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
NAME = 'PureDiscreteFrameRatchetAndRatEnergy'
MODULE = 'Goldbach.Research.PairedContinuation.' + NAME
NAMESPACE = 'ExactFlickerTheorem.Goldbach.Research.PairedContinuation'
source = ROOT / (MODULE.replace('.', '/') + '.lean')
raw = source.read_text()
blocked = {'omega', 'decide', 'native_decide', 'bv_decide', 'sorry', 'admit',
           'axiom', 'maxRecDepth', 'maxHeartbeats', 'unsafe', 'implemented_by'}
hits = sorted(set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", raw)) & blocked)
assert not hits, hits
for needle in ['Mathlib.Analysis', 'Mathlib.Data.Real', 'Mathlib.Data.Complex', 'ℝ', 'ℂ', 'arctan']:
    assert needle not in raw, needle
assert len(raw.splitlines()) < 800
assert raw.startswith('module\n')
assert '@[expose] public section' in raw
assert 'set_option autoImplicit false' in raw
names = re.findall(r'^theorem\s+(\w+)', raw, re.M)
audit = ROOT / 'Verification' / (NAME + 'Audit.lean')
audit.write_text('import ' + MODULE + '\n\nset_option autoImplicit false\n\n' + '\n'.join(
    '#print axioms ' + NAMESPACE + '.' + n for n in names) + '\n')
runner = [sys.executable, str(ROOT / 'tools/run_lean.py')]
commands = [
    ('compile', runner + [str(source), '-o', str(source.with_suffix('.olean')), '-DwarningAsError=true']),
    ('axioms', runner + [str(audit), '-DwarningAsError=true']),
    ('kernel', runner + ['leanchecker', '-v', MODULE]),
]
results = {}
for phase, cmd in commands:
    log = ROOT / 'Verification' / (NAME + '_' + phase + '.log')
    result = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_text(result.stdout)
    results[phase] = {'exit_code': result.returncode, 'log': str(log.relative_to(ROOT)),
                      'log_sha256': hashlib.sha256(log.read_bytes()).hexdigest()}
    print(json.dumps({'phase': phase, **results[phase]}), flush=True)
    if result.returncode:
        print(result.stdout, flush=True)
        raise SystemExit(result.returncode)
logtext = (ROOT / results['axioms']['log']).read_text()
entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", logtext, re.S)
axioms = {n: [a.strip() for a in v.split(',') if a.strip()] for n, v in entries}
assert set(axioms) == {NAMESPACE + '.' + n for n in names}
foundations = {a for v in axioms.values() for a in v}
assert foundations <= {'propext', 'Classical.choice', 'Quot.sound'}
receipt = {
    'module': MODULE,
    'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
    'source_lines': len(raw.splitlines()),
    'public_theorem_count': len(names),
    'theorems': names,
    'public_definition_count': len(re.findall(r'^def\s+', raw, re.M)),
    'private_helper_count': len(re.findall(r'^private (?:theorem|def)\s+', raw, re.M)),
    'warningAsError': True,
    'verification': results,
    'axiom_audit': axioms,
    'axioms': sorted(foundations),
    'all_public_theorems_audited': True,
    'raw_new_source_forbidden_identifiers': hits,
    'direct_imports': re.findall(r'^public import (\S+)', raw, re.M),
    'project_dependencies': [],
    'new_source_real_or_complex_carriers': False,
    'new_source_resource_overrides': [],
    'native_definitional_bridge_proved': False,
    'native_bridge_status': 'Source-equivalent carrier, ratchet and deletion formulas; no imported native FTDM identification theorem is asserted.',
    'transitive_toolchain_literal_cleanliness_certified': False,
    'scope': 'Exact natural prime-window transport, same-source separation, middle-core and Extremis geometry, prime-pair turnover, rational insertion/antitonicity/escape, and first-deletion coalescence weight.',
    'positive_margin_or_goldbach_closure_asserted': False,
}
(ROOT / 'Verification' / (NAME + 'Verification.json')).write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'status': 'passed', 'module': MODULE, 'theorems': len(names),
                  'source_sha256': receipt['source_sha256'], 'axioms': sorted(foundations)}), flush=True)
