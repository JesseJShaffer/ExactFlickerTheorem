#!/usr/bin/env python3
"""Replay the four additions using an existing pinned project environment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean', required=True)
    parser.add_argument('--leanchecker', required=True)
    parser.add_argument('--object-root', required=True)
    args = parser.parse_args()
    package = Path(__file__).resolve().parents[1]
    objects = Path(args.object_root).resolve()
    proof_dir = package / 'Goldbach/Research/PairedContinuation'
    order = ['NativeGroupedCarrierBridge', 'CanonicalSquareHorizonCapacity',
             'ConcreteGroupedCofactorLedger', 'GroupedSquareHorizonReceiver']
    prefix = 'ExactFlickerTheorem.Goldbach.Research.PairedContinuation.'
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    forbidden = re.compile(r'\b(?:omega|decide|native_decide|bv_decide|sorry|admit|axiom|'
                           r'maxRecDepth|maxHeartbeats|unsafe|implemented_by)\b')
    reports = []
    for name in order:
        source = proof_dir / (name + '.lean')
        raw = source.read_bytes()
        text = raw.decode('utf-8')
        declarations = re.findall(r'^(?:theorem|def)\s+(\w+)', text, re.M)
        theorems = re.findall(r'^theorem\s+(\w+)', text, re.M)
        module = 'Goldbach.Research.PairedContinuation.' + name
        audit = package / 'Verification' / (name + 'Audit.lean')
        audit.write_text('module\n\npublic import ' + module +
                         '\n\nset_option autoImplicit false\n\n' +
                         ''.join('#print axioms ' + prefix + n + '\n' for n in declarations))
        obj = objects / (module.replace('.', '/') + '.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        stages = [
            ('compile', [args.lean, '-DwarningAsError=true', '-o', str(obj), str(source)]),
            ('axioms', [args.lean, '-DwarningAsError=true', str(audit)]),
            ('kernel', [args.leanchecker, '-v', module]),
        ]
        outcomes = []
        for stage, command in stages:
            before = time.monotonic()
            result = subprocess.run(command, capture_output=True, text=True)
            log = package / 'Verification' / (name + '_' + stage + '.log')
            log.write_text(result.stdout + result.stderr)
            outcomes.append({'stage': stage, 'command': command,
                             'exit_code': result.returncode,
                             'seconds': round(time.monotonic() - before, 3),
                             'log': str(log.relative_to(package))})
            if result.returncode:
                raise RuntimeError(name + ' ' + stage + ': ' + result.stdout + result.stderr)
        foundation_text = (package / 'Verification' / (name + '_axioms.log')).read_text()
        dependencies = re.findall(r'depends on axioms: \[([^\]]*)\]', foundation_text, re.S)
        parsed = [{a.strip() for a in block.split(',') if a.strip()} for block in dependencies]
        found_names = re.findall(r"'([^']+)' (?:depends on axioms|does not depend on any axioms)",
                                 foundation_text)
        if set(found_names) != {prefix + n for n in declarations}:
            raise RuntimeError('Incomplete declaration audit: ' + name)
        if any(not d <= allowed for d in parsed):
            raise RuntimeError('Unexpected foundational dependency: ' + name)
        hits = [{'line': i, 'tokens': forbidden.findall(line)}
                for i, line in enumerate(text.splitlines(), 1) if forbidden.search(line)]
        report = {
            'source': str(source.relative_to(package)), 'sha256': hashlib.sha256(raw).hexdigest(),
            'lines': len(text.splitlines()), 'public_theorems': len(theorems),
            'public_definitions': len(declarations) - len(theorems),
            'audited_public_declarations': declarations, 'results': outcomes,
            'foundation_dependencies': sorted(set().union(*parsed)), 'source_token_hits': hits,
            'auto_implicit_false': 'set_option autoImplicit false' in text,
            'under_800_lines': len(text.splitlines()) < 800,
            'continuous_import_hits': re.findall(r'^.*import Mathlib\.(?:Analysis|Data\.Real|Data\.Complex).*$', text, re.M),
        }
        if hits or not report['auto_implicit_false'] or not report['under_800_lines'] or report['continuous_import_hits']:
            raise RuntimeError('Source hygiene failure: ' + name)
        (package / 'Verification' / (name + 'Verification.json')).write_text(json.dumps(report, indent=2) + '\n')
        reports.append(report)
        print(name + ': all gates passed', flush=True)
    total = {
        'status': 'verified', 'module_count': len(reports),
        'public_theorem_count': sum(r['public_theorems'] for r in reports),
        'public_definition_count': sum(r['public_definitions'] for r in reports),
        'checker_scope': 'Separate replay of each new module against its imported environment; no fresh replay of all imports.',
        'global_strict_margin_proved': False, 'historical_capstone_repaired': False,
        'literal_whole_dependency_token_contract': 'Not satisfied; see selected native dependency token receipt and pinned v6 contract note.',
        'modules': reports,
    }
    (package / 'Verification' / 'V7Verification.json').write_text(json.dumps(total, indent=2) + '\n')
    print(json.dumps({k: total[k] for k in ('status', 'module_count', 'public_theorem_count', 'public_definition_count')}))


if __name__ == '__main__':
    main()
