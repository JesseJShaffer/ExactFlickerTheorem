"""Recheck the three standalone modules in a configured pinned Lean project.

Run with MUR_V6_PROJECT=/absolute/path/to/project python tools/verify_release.py.
The project must provide Lean 4.36.0, the recorded Mathlib revision, and
leanchecker. Existing evidence files are preserved; fresh output goes to Replay.
"""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
RUNNER = ROOT / 'tools/run_lean.py'
OUTPUT = ROOT / 'Replay'
NAMESPACE = 'ExactFlickerTheorem.Goldbach.Research.PairedContinuation.'
NAMES = ['GroupedCreditAdmission', 'PureDiscreteFrameRatchetAndRatEnergy',
         'GrowingFullWaveKorialObstruction']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
EXPECTED_MATHLIB = '8f0b06a5e55dda386538d4d631fca67d6a523055'


def run(label, args):
    result = subprocess.run([sys.executable, str(RUNNER), *args],
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log = OUTPUT / (label + '.log')
    log.write_text(result.stdout)
    if result.returncode:
        raise SystemExit(f'{label} failed; inspect {log}')
    return {'exit_code': 0, 'log': str(log.relative_to(ROOT)),
            'sha256': hashlib.sha256(log.read_bytes()).hexdigest()}


def main():
    OUTPUT.mkdir(exist_ok=True)
    runtime = run('runtime', ['lean', '--version'])
    if 'version 4.36.0' not in (OUTPUT / 'runtime.log').read_text():
        raise SystemExit('This receipt requires Lean 4.36.0.')
    records = []
    for name in NAMES:
        module = 'Goldbach.Research.PairedContinuation.' + name
        path = ROOT / (module.replace('.', '/') + '.lean')
        source = path.read_text()
        names = re.findall(r'^theorem\s+([A-Za-z0-9_]+)', source, re.M)
        if len(source.splitlines()) >= 800:
            raise SystemExit(f'{name} exceeds the requested main-module budget.')
        compile_result = run(name + '_compile', [str(path), '-o', str(path.with_suffix('.olean')),
                                                '-DwarningAsError=true'])
        audit = OUTPUT / (name + 'Audit.lean')
        audit.write_text('module\npublic import ' + module +
                         '\nset_option autoImplicit false\n' +
                         ''.join('#print axioms ' + NAMESPACE + n + '\n' for n in names))
        axiom_result = run(name + '_axioms', [str(audit), '-DwarningAsError=true'])
        text = (OUTPUT / (name + '_axioms.log')).read_text()
        rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
        found = {n: sorted(x.strip() for x in value.split(',') if x.strip()) for n, value in rows}
        for theorem in names:
            values = found.get(NAMESPACE + theorem)
            if values is None or not set(values) <= ALLOWED:
                raise SystemExit(f'Unexpected or missing foundation result: {theorem}')
        kernel = run(name + '_kernel', ['leanchecker', '-v', module])
        records.append({'module': module, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                        'lines': len(source.splitlines()), 'public_theorems': len(names),
                        'compile': compile_result, 'axioms': axiom_result,
                        'kernel': kernel, 'public_foundations': found})
    combined = OUTPUT / 'AllImports.lean'
    combined.write_text('module\n' + ''.join('public import Goldbach.Research.PairedContinuation.'
                         + n + '\n' for n in NAMES) + 'set_option autoImplicit false\n')
    combined_result = run('AllImports', [str(combined), '-DwarningAsError=true'])
    receipt = {'runtime': runtime, 'expected_mathlib_revision': EXPECTED_MATHLIB,
               'mathlib_revision_note': 'Check your project manifest against this revision before use.',
               'modules': records, 'combined_import': combined_result,
               'scope': 'Three standalone modules; no global closure or native receiver is asserted.'}
    (OUTPUT / 'ReplayVerification.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'result': 'passed', 'modules': len(records),
                      'public_theorems': sum(x['public_theorems'] for x in records),
                      'receipt': str(OUTPUT / 'ReplayVerification.json')}))


if __name__ == '__main__':
    main()
