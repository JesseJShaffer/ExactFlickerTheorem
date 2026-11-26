"""Narrow verification for the native quantitative credit-admission bridge."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys

BASE = Path(__file__).resolve().parents[1]
MODULE = 'MURClosure.CreditAdmissionBound'
SOURCE = BASE / 'MURClosure/CreditAdmissionBound.lean'
spec = importlib.util.spec_from_file_location('prior_verifier', BASE / 'delivery_support/verify.py')
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


clean = v.strip_comments_and_strings(SOURCE.read_text())
forbidden = v.FORBIDDEN_TOKENS | {'omega', 'bv_decide', 'sorryAx', 'ofReduceBool', 'trustCompiler'}
hits = sorted(set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", clean)) & forbidden)
assert not hits, hits
assert 'set_option autoImplicit false' in clean
assert not re.search(r'set_option\s+(?:maxRecDepth|maxHeartbeats)', clean)
names = re.findall(r'^theorem\s+(\w+)', clean, re.M)
native_names = [
    'ExactFlickerTheorem.Goldbach.Research.CatalanCorrelatedOwners.mem_cleanJoint',
    'ExactFlickerTheorem.Goldbach.Research.CatalanCorrelatedOwners.t11_lower_le_cleanJoint',
]
frozen = {
    'MURClosure/CreditBankGrowth.lean': 'be0171498277b17aac4fea4d2407998b5a51f3a7e9c44227b208774d0497c44f',
    'MURClosure/CreditCutoffPromotion.lean': 'ca9d57b4be6bb2dd6d8a3e3299ed37610d11f2f730e89d93dde5a1203201b8a9',
    'native_kernel/Goldbach/Research/CatalanCorrelatedOwners.lean':
        '7a6f4a530c339716f68a8ba92f1a2c9fd6f1431704cf05effac4f19b405096a2',
}
for path, expected in frozen.items():
    assert sha(BASE / path) == expected, path

audit = BASE / 'Verification/CreditAdmissionBoundAudit.lean'
audit.write_text('import ' + MODULE + '\n\n' + '\n'.join(
    '#print axioms ' + n for n in
    ['FiveUP.MUR.ReciprocalCofactor.' + x for x in names] + native_names) + '\n')
env = dict(os.environ)
env['LEAN_PATH'] = str(BASE / 'native_kernel')
runner = [sys.executable, str(BASE / 'runtime/run_lean.py')]
commands = [
    ('compile', runner + [str(SOURCE), '-o', str(SOURCE.with_suffix('.olean')), '-DwarningAsError=true']),
    ('axioms', runner + [str(audit), '-DwarningAsError=true']),
    ('kernel', runner + ['leanchecker', '-v', MODULE]),
]
results = {}
for phase, command in commands:
    log = BASE / ('Verification/CreditAdmissionBound_' + phase + '.log')
    result = subprocess.run(command, cwd=BASE, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_text(result.stdout)
    results[phase] = {'exit_code': result.returncode, 'log': str(log.relative_to(BASE)),
                      'log_sha256': sha(log), 'command': command}
    print(json.dumps({'phase': phase, 'exit_code': result.returncode}), flush=True)
    if result.returncode:
        print(result.stdout, flush=True)
        raise SystemExit(result.returncode)

axiom_text = (BASE / results['axioms']['log']).read_text()
matches = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", axiom_text, re.S)
axiom_map = {name: [x.strip() for x in raw.split(',') if x.strip()] for name, raw in matches}
public_names = {'FiveUP.MUR.ReciprocalCofactor.' + n for n in names}
assert set(axiom_map) == public_names | set(native_names)
dependencies = {a for values in axiom_map.values() for a in values}
assert dependencies <= v.ALLOWED_AXIOMS, dependencies
for path, expected in frozen.items():
    assert sha(BASE / path) == expected, path

manifest = json.loads((BASE / 'native_kernel/source_manifest.json').read_text())
selected_modules = {
    'Goldbach.Research.CatalanCorrelatedOwners': ['mem_cleanJoint', 't11_lower_le_cleanJoint'],
    'FlickerWaveform.PrimeFlicker_Definitions': ['dvd_wave_iff_clock',
        'shiftedClockCountNat_eq_intFloor_and_card'],
}
source_records = []
for item in manifest['files']:
    if item['module'] not in selected_modules:
        continue
    source_path = Path(item['path'])
    assert sha(source_path) == item['sha256']
    lines = source_path.read_text().splitlines()
    source_records.append({
        'module': item['module'], 'path': str(source_path), 'url': item['url'],
        'sha256': item['sha256'], 'manifest_hash_matches': True,
        'compiled_olean_present': source_path.with_suffix('.olean').exists(),
        'source_modified': False,
        'declarations': [{'name': n, 'line': next(i + 1 for i, line in enumerate(lines)
              if line.startswith('theorem ' + n + ' '))} for n in selected_modules[item['module']]],
    })
sources_path = BASE / 'Verification/CreditAdmissionBoundSources.json'
sources_path.write_text(json.dumps({
    'module': MODULE, 'native_source_manifest': 'native_kernel/source_manifest.json',
    'sources': source_records, 'frozen_local_dependency_sha256': frozen,
    'selected_native_axiom_audit': {n: axiom_map[n] for n in native_names},
    'native_leaf_replayed_this_turn': False,
    'status': 'Native files reused unchanged from the compiled baseline; selected theorem axioms checked anew.',
}, indent=2) + '\n')

receipt = {
    'module': MODULE, 'source': str(SOURCE), 'source_sha256': sha(SOURCE),
    'source_lines': len(SOURCE.read_text().splitlines()),
    'definitions': len(re.findall(r'^def\s+', clean, re.M)),
    'public_theorem_count': len(names), 'theorems': names,
    'private_theorem_count': len(re.findall(r'^private theorem\s+', clean, re.M)),
    'warningAsError': True, 'verification': results,
    'audit_source': str(audit.relative_to(BASE)),
    'axiom_audit': {n: axiom_map[n] for n in sorted(public_names)},
    'selected_native_axiom_audit': {n: axiom_map[n] for n in native_names},
    'axioms': sorted(dependencies), 'all_public_theorems_audited': True,
    'new_source_forbidden_identifiers': hits, 'resource_overrides': [],
    'autoImplicit_false': True, 'full_square_cutoff': True,
    'cofactor_rank_restriction': False, 'positive_margin_asserted': False,
    'native_sources_modified': False, 'frozen_prior_modules_modified': False,
    'frozen_dependency_sha256': frozen,
    'native_sources_manifest': str(sources_path.relative_to(BASE)),
    'source_crosswalk': 'Verification/CreditAdmissionSourceCrosswalk.md',
    'scope': 'Native T11 cleaned-cell lower estimate transported to the actual reflected-LPF row; native consecutive-prime admission, headroom-aware gain, and earlier-owner cap recurrence.',
    'formal_results': [
        'The native cleanJoint physical cell equals the image of the existing jointComplementOwnerRow.',
        'Lower earlier-source vetoes are exactly empty by the established outer LPF ownership.',
        'Remaining reflected veto counts retain the exact native clock phase and gcd compatibility guard.',
        'Proper-credit cardinal minus the sum of earlier reflected veto counts bounds the reflected-LPF row from below.',
        'At a consecutive prime cutoff this floor bounds genuinely novel credit and usable cap gain after headroom.',
        'The sum of headroom-adjusted floors over promotionEarlierOwners bounds the true gain.',
        'The new earlier-owner cap plus that summed floor is at most the old earlier-owner cap without a margin hypothesis.',
    ],
    'limits': [
        'This finite lower estimate may be zero because distinct earlier reflected vetoes may overlap.',
        'Exact finite phase counts are retained; no uniform positive admission or all-target surplus is proved.',
        'The generic physical theorem requires reflected addresses at least two; the native upper window proves this guard.',
        'No numerical scan or fresh primality enumeration was performed.',
        'New-source tactic hygiene is checked; imported native tactic hygiene is not reclassified.',
    ],
}
(BASE / 'Verification/CreditAdmissionBoundVerification.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'module': MODULE, 'source_sha256': receipt['source_sha256'],
                  'public_theorem_count': len(names), 'status': 'passed'}), flush=True)
