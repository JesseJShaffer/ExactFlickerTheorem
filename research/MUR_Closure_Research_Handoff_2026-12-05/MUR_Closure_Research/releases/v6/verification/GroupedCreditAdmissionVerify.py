"""Compile and independently check the isolated grouped-admission source."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
NAME = 'GroupedCreditAdmission'
MODULE = 'Goldbach.Research.PairedContinuation.' + NAME
NS = 'ExactFlickerTheorem.Goldbach.Research.PairedContinuation.'
SOURCE = ROOT / 'Goldbach/Research/PairedContinuation' / (NAME + '.lean')
text = SOURCE.read_text()
forbidden = ['omega', 'decide', 'native_decide', 'bv_decide', 'sorry', 'admit',
             'axiom', 'maxRecDepth', 'maxHeartbeats', 'unsafe', 'implemented_by']
hits = [name for name in forbidden if re.search(r'\b' + name + r'\b', text)]
assert not hits, hits
assert 'set_option autoImplicit false' in text
assert len(text.splitlines()) < 800
assert not any(s in text for s in ['Mathlib.Analysis', 'Mathlib.Data.Real',
                                  'Mathlib.Data.Complex', 'ℝ', 'arctan'])
names = re.findall(r'^theorem\s+(\w+)', text, re.M)
audit = ROOT / 'verification' / (NAME + 'Audit.lean')
audit.write_text('module\n\npublic import ' + MODULE + '\n\n'
                 'set_option autoImplicit false\n\n' + '\n'.join(
                     '#print axioms ' + NS + n for n in names) + '\n')
runner = [sys.executable, str(ROOT / 'tools/run_lean.py')]
commands = [
    ('compile', runner + [str(SOURCE), '-o', str(SOURCE.with_suffix('.olean')), '-DwarningAsError=true']),
    ('axioms', runner + [str(audit), '-DwarningAsError=true']),
    ('kernel', runner + ['leanchecker', '-v', MODULE]),
]
phases = {}
for phase, cmd in commands:
    out = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = ROOT / 'verification' / (NAME + '_' + phase + '.log')
    log.write_text(out.stdout)
    phases[phase] = {'exit_code': out.returncode, 'log': str(log.relative_to(ROOT)),
                     'sha256': hashlib.sha256(log.read_bytes()).hexdigest()}
    print(json.dumps({'phase': phase, 'exit_code': out.returncode}), flush=True)
    if out.returncode:
        print(out.stdout)
        raise SystemExit(out.returncode)
audit_text = (ROOT / phases['axioms']['log']).read_text()
blocks = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit_text, re.S)
depmap = {name: [a.strip() for a in raw.split(',') if a.strip()] for name, raw in blocks}
assert set(depmap) == {NS + n for n in names}
deps = {a for values in depmap.values() for a in values}
assert deps <= {'propext', 'Classical.choice', 'Quot.sound'}, deps
receipt = {
    'module': MODULE, 'source': str(SOURCE.relative_to(ROOT)),
    'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    'line_count': len(text.splitlines()), 'public_theorem_count': len(names),
    'definition_count': len(re.findall(r'^def\s+', text, re.M)),
    'private_theorem_count': len(re.findall(r'^private theorem\s+', text, re.M)),
    'instance_count': len(re.findall(r'^instance\s+', text, re.M)),
    'theorems': names, 'all_public_theorems_audited': True, 'axiom_audit': depmap,
    'axioms': sorted(deps), 'verification': phases, 'warningAsError': True,
    'new_source_literal_token_hits': hits,
    'direct_imports': re.findall(r'^public import\s+(\S+)', text, re.M),
    'old_project_imports': [], 'real_or_analysis_direct_imports': [],
    'native_stage_receiver_connected': False,
    'all_eight_native_invariants_integrated': False,
    'transitive_toolchain_literal_cleanliness_claimed': False,
    'uniform_positive_margin_asserted': False,
    'scope': 'Grouped finite-carrier identities and monotonicity, physical reflected LPF, complete-wheel original-phase counts, exact reciprocal square clips, headroom-adjusted finite-path telescoping.',
    'remaining_integration': 'Instantiate actual native FTDM carriers, consecutive-prime stage and promotion receiver through a separately reviewed native adapter. This independent source does not import or silently replace those native structures.',
    'period_correction': 'The exact physical period includes every lower-owner prime and selected veto prime; each remaining-veto count additionally includes that veto source. A checked native-rail example disproves the smaller requested period.'
}
destination = ROOT / 'verification' / (NAME + 'Verification.json')
destination.write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({k: receipt[k] for k in ['module', 'line_count', 'public_theorem_count',
                                       'source_sha256', 'axioms']}), flush=True)
