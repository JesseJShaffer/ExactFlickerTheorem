"""Validate recorded Lean evidence and replace the targeted supplement.

This workspace-specific packager does not compile Lean or alter source receipts.
Its main guard permits syntax inspection without rebuilding the deliverables.
"""

from pathlib import Path
import hashlib
import importlib.util
import json
import re
import zipfile


BASE = Path('/workspace/scratch/f9893c601305/reciprocal_work')
OUT = Path('/workspace/scratch/f9893c601305/even_flicker_research/deliverables')
RESEARCH = OUT.parent
CAP = RESEARCH / 'centered_cap_replay'
PRIOR = ('MURClosure.TargetedFlicker', 'MURClosure.TargetTaxonomy')
CONTINUATION = (
    'MURClosure.TargetedNativeBudget', 'MURClosure.NativePvenCofactor',
    'MURClosure.FullPvenLedger', 'MURClosure.SixFamilyCollision',
    'MURClosure.UpperRasterMUR', 'MURClosure.UpperRasterCollision',
)
ANCHORED = (
    'MURClosure.AnchoredCosetBisection', 'MURClosure.FractionalFrameShear',
    'MURClosure.FullWaveGap', 'MURClosure.JointPlacementCredit',
    'MURClosure.NativePromotionMUR',
)
PROMOTION = (
    'MURClosure.LastSourceCapacity', 'MURClosure.PromotionOwnerLedger',
    'MURClosure.ProperCreditClock', 'MURClosure.ProperCreditBudget',
    'MURClosure.SquareHorizonStage',
)
SHORT_WINDOW_POSITION = (
    'MURClosure.ShortWindowCredit', 'MURClosure.IncorporatedCreditClock',
    'MURClosure.ShortCreditUnion', 'MURClosure.CayleyPhasePosition',
)
VETO_ENERGY = (
    'MURClosure.VetoOwnerLedger', 'MURClosure.VetoCreditBudget',
    'MURClosure.ShortCreditPairClock', 'MURClosure.GroupedVetoClock',
    'MURClosure.CayleyChordEnergy', 'MURClosure.NativeCayleyEscape',
)
ADMISSION_TRANSPORT = (
    'MURClosure.CreditBankGrowth', 'MURClosure.CreditCutoffPromotion',
    'MURClosure.CreditAdmissionBound', 'MURClosure.MURFrameTransport',
)
PRESERVED_MODULES = PRIOR + CONTINUATION + ANCHORED + PROMOTION + SHORT_WINDOW_POSITION + VETO_ENERGY
AUDITED_MODULES = PRESERVED_MODULES + ADMISSION_TRANSPORT
# Frozen source, complete public audit, and independent replay: six declarations.
NATIVE_CAYLEY_ESCAPE_COUNT = 6
# Final complete public audits and independent replay are frozen.
CREDIT_ADMISSION_BOUND_COUNT = 8
MUR_FRAME_TRANSPORT_COUNT = 18
EXPECTED_COUNTS = dict(zip(PRIOR + CONTINUATION, (10, 18, 24, 16, 19, 23, 8, 10)))
EXPECTED_COUNTS.update({
    'MURClosure.AnchoredCosetBisection': 25,
    'MURClosure.FractionalFrameShear': 28,
    'MURClosure.FullWaveGap': 31,
    'MURClosure.JointPlacementCredit': 20,
    'MURClosure.NativePromotionMUR': 6,
    'MURClosure.LastSourceCapacity': 11,
    'MURClosure.PromotionOwnerLedger': 9,
    'MURClosure.ProperCreditClock': 9,
    'MURClosure.ProperCreditBudget': 7,
    'MURClosure.SquareHorizonStage': 3,
    'MURClosure.ShortWindowCredit': 9,
    'MURClosure.IncorporatedCreditClock': 7,
    'MURClosure.ShortCreditUnion': 12,
    'MURClosure.CayleyPhasePosition': 11,
    'MURClosure.VetoOwnerLedger': 11,
    'MURClosure.VetoCreditBudget': 7,
    'MURClosure.ShortCreditPairClock': 9,
    'MURClosure.GroupedVetoClock': 10,
    'MURClosure.CayleyChordEnergy': 15,
    'MURClosure.NativeCayleyEscape': NATIVE_CAYLEY_ESCAPE_COUNT,
    'MURClosure.CreditBankGrowth': 17,
    'MURClosure.CreditCutoffPromotion': 6,
    'MURClosure.CreditAdmissionBound': CREDIT_ADMISSION_BOUND_COUNT,
    'MURClosure.MURFrameTransport': MUR_FRAME_TRANSPORT_COUNT,
})
ANCHOR_SOURCE_NAMES = (
    'TargetEnvelopeBisection.lean', 'StitchedWideBandGapAndFirstIncidence.lean',
    'Stage23DonorWindow.lean', 'MovingDonorWindow.lean', 'PrimorialWaveStage19.lean',
)
ANCHOR_MANIFEST_NAMES = ('source_manifest.json', 'extra_source_manifest.json')
CAYLEY_SOURCE_NAMES = (
    'DualCayleyEndpointDecoder.lean', 'PtolemyPythagorasEnergyPincerAndMomentFloor.lean',
    'CayleyPeanoPromotion.lean', 'REPORT_Ptolemy_Harmonic_Shadow_v2.md',
)
BINARY_SUFFIXES = {'.olean', '.ilean', '.o', '.so', '.a', '.dll', '.dylib', '.exe', '.pyc'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding='utf-8'))


def is_intermediate(path):
    return re.search(r'(^|[._-])(?:transfer|payload|tmp|pending)(?:[._-]|$)',
                     path.name, re.I) is not None


def is_exploratory(path):
    return 'probe' in path.stem.lower()


def relative_base(path):
    path = Path(path)
    return (path if path.is_absolute() else BASE / path).relative_to(BASE).as_posix()


def evidence_group(module):
    if module in PRIOR:
        return 'prior_supplement'
    if module in CONTINUATION:
        return 'raster_continuation'
    if module in ANCHORED:
        return 'anchored_continuation'
    if module in PROMOTION:
        return 'promotion_continuation'
    if module in SHORT_WINDOW_POSITION:
        return 'short_window_position_continuation'
    if module in VETO_ENERGY:
        return 'veto_energy_continuation'
    require(module in ADMISSION_TRANSPORT, f'Unknown evidence group: {module}')
    return 'source_admission_transport_continuation'


def inspect_source(path, verifier):
    """Read imports and public theorem names, tracking ordinary namespace scopes."""
    clean = verifier.strip_comments_and_strings(path.read_text(encoding='utf-8'))
    stack, namespace, names = [], '', []
    for line_number, line in enumerate(clean.splitlines(), 1):
        command = re.match(r'^(namespace|section)(?:\s+([^\s]+))?\s*$', line)
        if command:
            kind, name = command.group(1), command.group(2) or ''
            require(kind != 'namespace' or name, f'Unnamed namespace: {path}:{line_number}')
            stack.append((name, namespace))
            if kind == 'namespace':
                namespace = (name.removeprefix('_root_.') if name.startswith('_root_.')
                             else '.'.join(filter(None, (namespace, name))))
            continue
        end = re.match(r'^end(?:\s+([^\s]+))?\s*$', line)
        if end:
            require(stack, f'Unmatched end: {path}:{line_number}')
            name, previous = stack.pop()
            require(not end.group(1) or end.group(1) in {name, name.split('.')[-1], namespace},
                    f'Unexpected end label: {path}:{line_number}')
            namespace = previous
            continue
        declaration = re.match(
            r'^(?:@\[[^\n]*\]\s*)?((?:(?:private|protected|public|noncomputable)\s+)*)'
            r'(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_\x27.]*)', line)
        if declaration and 'private' not in declaration.group(1).split():
            name = declaration.group(2)
            names.append(name.removeprefix('_root_.') if name.startswith('_root_.')
                         else '.'.join(filter(None, (namespace, name))))
    require(not stack, f'Unclosed namespace or section: {path}')
    require(len(names) == len(set(names)), f'Duplicate public declaration: {path}')
    imports = []
    for match in re.finditer(r'(?m)^(?:public\s+)?import\s+([^\n]+)$', clean):
        imports.extend(match.group(1).split())
    return {'sha256': digest(path), 'public_theorems': names, 'imports': imports, 'clean': clean}


def evidence_specs():
    """Normalize recorded fields while keeping source-of-record receipts intact."""
    specs = []
    repair_path = 'Verification/TargetedModulesLaw5Repair.json'
    repair = {r['module']: r for r in read_json(BASE / repair_path)}
    for module in PRIOR:
        r = repair[module]
        specs.append(dict(module=module, receipt=repair_path, sha256=r['sha256_after'],
                          count=r['public_theorems_audited'], warning_as_error=True,
                          compile_exit=r['compile_exit_code'], compile_log=r['compile_log'],
                          audit_exit=r['audit_exit_code'], audit_source=r['audit_source'],
                          audit_log=r['audit_log'], kernel_exit=r['leanchecker_exit_code'],
                          kernel_log=r['leanchecker_log']))

    rel = 'targeted_native_budget_receipt.json'
    r = read_json(BASE / rel)
    specs.append(dict(module=r['module'], receipt=rel, sha256=r['source_sha256'],
                      count=r['public_theorem_count'], names=r['public_theorems'],
                      warning_as_error=r['warnings_as_errors'],
                      compile_exit=r['compile_exit_code'], compile_log=r['logs'][0],
                      audit_exit=r['axiom_audit_exit_code'], audit_source=r['audit_source'],
                      audit_log=r['logs'][1], kernel_exit=r['independent_kernel_replay_exit_code'],
                      kernel_log=r['logs'][2]))
    for name in ('NativePvenCofactor', 'UpperRasterMUR'):
        rel = f'Verification/{name}Verification.json'
        r = read_json(BASE / rel)
        specs.append(dict(module=r['module'], receipt=rel, sha256=r['source_sha256'],
                          count=r['public_theorems_audited'],
                          warning_as_error=r['compile_warningAsError'],
                          compile_exit=r['compile_exit_code'], compile_log=None,
                          audit_exit=r['audit_exit_code'],
                          audit_source=f'Verification/{name}AxiomAudit.lean',
                          audit_log=r['audit_log'], kernel_exit=r['leanchecker_exit_code'],
                          kernel_log=r['leanchecker_log']))

    for name in ('FullPvenLedger', 'AnchoredCosetBisection', 'JointPlacementCredit',
                 'PromotionOwnerLedger', 'ShortCreditUnion', 'CayleyPhasePosition',
                 'VetoOwnerLedger', 'VetoCreditBudget', 'ShortCreditPairClock',
                 'GroupedVetoClock', 'CayleyChordEnergy', 'NativeCayleyEscape',
                 'CreditBankGrowth', 'CreditCutoffPromotion', 'CreditAdmissionBound',
                 'MURFrameTransport'):
        rel = f'Verification/{name}Verification.json'
        r = read_json(BASE / rel)
        rv = r['verification']
        default_audit = (f'Verification/{name}AxiomAudit.lean' if name == 'FullPvenLedger'
                         else f'Verification/{name}Audit.lean')
        specs.append(dict(module=r['module'], receipt=rel, sha256=r['source_sha256'],
                          count=r['public_theorem_count'], names=r['theorems'],
                          warning_as_error=r['warningAsError'],
                          compile_exit=rv['compile']['exit_code'], compile_log=rv['compile']['log'],
                          audit_exit=rv['axioms']['exit_code'],
                          audit_source=r.get('audit_source', default_audit),
                          audit_log=rv['axioms']['log'], kernel_exit=rv['kernel']['exit_code'],
                          kernel_log=rv['kernel']['log'],
                          selected_native_axioms=r.get('selected_native_axiom_audit', {})))
    for name in ('SixFamilyCollision', 'UpperRasterCollision', 'FullWaveGap',
                 'LastSourceCapacity', 'SquareHorizonStage', 'ShortWindowCredit'):
        rel = f'Verification/{name}Audit.json'
        r = read_json(BASE / rel)
        specs.append(dict(module=r['module'], receipt=rel, sha256=r['source_sha256'],
                          count=r['public_theorem_count'], names=r['theorems'],
                          warning_as_error=True,
                          compile_exit=r['warningAsError_compile']['exit_code'],
                          compile_log=r['warningAsError_compile']['log'],
                          audit_exit=r['axiom_audit']['exit_code'],
                          audit_source=f'Verification/{name}Audit.lean',
                          audit_log=r['axiom_audit']['log'],
                          kernel_exit=r['independent_kernel_replay']['exit_code'],
                          kernel_log=r['independent_kernel_replay']['log']))
        require(r['axiom_audit']['audited_public_theorems'] == r['public_theorem_count'],
                f'Inconsistent receipt theorem counts: {rel}')

    for name in ('FractionalFrameShear', 'NativePromotionMUR',
                 'ProperCreditClock', 'ProperCreditBudget', 'IncorporatedCreditClock'):
        rel = f'Verification/{name}Verification.json'
        r = read_json(BASE / rel)
        specs.append(dict(module=r['module'], receipt=rel, sha256=r['source_sha256'],
                          count=r['public_theorem_count'], names=r['public_theorems'],
                          warning_as_error=r['warnings_as_errors'],
                          compile_exit=r['compile_exit_code'],
                          compile_log=f'Verification/{name}Compile.log',
                          audit_exit=r['axiom_audit_exit_code'],
                          audit_source=f'Verification/{name}Audit.lean',
                          audit_log=f'Verification/{name}Axioms.log',
                          kernel_exit=r['independent_kernel_replay_exit_code'],
                          kernel_log=f'Verification/{name}Kernel.log'))
        require(r['axiom_audited_count'] == r['public_theorem_count'],
                f'Inconsistent {name} audit count')
    by_module = {s['module']: s for s in specs}
    require(len(specs) == len(by_module) and set(by_module) == set(AUDITED_MODULES),
            'Unexpected audited module inventory')
    return [by_module[m] for m in AUDITED_MODULES]


def validate_module(spec, inspected, verifier, forbidden):
    module = spec['module']
    info = inspected[module]
    path = BASE / (module.replace('.', '/') + '.lean')
    require(info['sha256'] == spec['sha256'], f'Stale source receipt: {module}')
    names = info['public_theorems']
    require(len(names) == spec['count'] == EXPECTED_COUNTS.get(module, spec['count']) and names,
            f'Public theorem count differs: {module}')
    if 'names' in spec:
        require(len(spec['names']) == len(set(spec['names'])) and
                set(spec['names']) == {n.rsplit('.', 1)[-1] for n in names},
                f'Receipt declaration inventory differs: {module}')
    tokens = set(re.findall(r'[A-Za-z_][A-Za-z0-9_\x27]*', info['clean']))
    require(not tokens & forbidden, f'Forbidden source identifiers: {module}: {tokens & forbidden}')
    require(re.search(r'(?m)^set_option\s+autoImplicit\s+false\s*$', info['clean']),
            f'Missing autoImplicit false: {module}')
    require(not re.search(r'\bset_option\s+(?:maxHeartbeats|maxRecDepth)\b', info['clean']),
            f'Resource override in new source: {module}')
    require(spec['warning_as_error'] is True, f'No warningAsError compilation record: {module}')
    require(spec['compile_exit'] == spec['audit_exit'] == spec['kernel_exit'] == 0,
            f'Failed recorded verification: {module}')
    require(path.with_suffix('.olean').is_file(), f'Missing local compiled object: {module}')

    rels = {key: relative_base(spec[key]) for key in ('audit_source', 'audit_log', 'kernel_log')}
    rels['receipt'] = relative_base(spec['receipt'])
    if spec['compile_log']:
        rels['compile_log'] = relative_base(spec['compile_log'])
    for rel in rels.values():
        require((BASE / rel).is_file(), f'Missing verification evidence: {rel}')
    audit_source = verifier.strip_comments_and_strings((BASE / rels['audit_source']).read_text())
    directives = re.findall(r'(?m)^#print\s+axioms\s+([^\s]+)\s*$', audit_source)
    selected_native = spec.get('selected_native_axioms', {})
    if selected_native:
        require(module == 'MURClosure.CreditAdmissionBound' and set(selected_native) == {
            'ExactFlickerTheorem.Goldbach.Research.CatalanCorrelatedOwners.mem_cleanJoint',
            'ExactFlickerTheorem.Goldbach.Research.CatalanCorrelatedOwners.t11_lower_le_cleanJoint'},
            f'Unexpected supplementary native audit: {module}')
    expected_audits = set(names) | set(selected_native)
    require(len(expected_audits) == len(names) + len(selected_native),
            f'Native audit duplicates a new theorem: {module}')
    require(len(directives) == len(expected_audits) and set(directives) == expected_audits,
            f'Audit source does not cover every public declaration exactly once: {module}')
    log = (BASE / rels['audit_log']).read_text()
    audited = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.S)
    require(len(audited) == len(expected_audits) and {a[0] for a in audited} == expected_audits,
            f'Axiom log does not cover every public declaration exactly once: {module}')
    axioms = {}
    for theorem, deps in audited:
        dependencies = [s.strip() for s in deps.split(',') if s.strip()]
        require(set(dependencies) <= verifier.ALLOWED_AXIOMS,
                f'Nonstandard dependency: {theorem}: {dependencies}')
        if theorem in selected_native:
            require(set(dependencies) == set(selected_native[theorem]),
                    f'Selected native audit differs from its receipt: {theorem}')
        else:
            axioms[theorem] = dependencies
    replay = (BASE / rels['kernel_log']).read_text()
    require(re.search(r'(?m)^replaying ' + re.escape(module) + r'\s*$', replay),
            f'Missing independent replay record: {module}')
    for key in ('compile_log', 'audit_log', 'kernel_log'):
        if key in rels:
            text = (BASE / rels[key]).read_text()
            require(not re.search(r'(?im)\b(?:error|warning):', text),
                    f'Diagnostic in successful verification log: {rels[key]}')
    evidence = {rel: digest(BASE / rel) for rel in sorted(set(rels.values()))}
    return {
        'module': module,
        'group': evidence_group(module),
        'source_sha256': info['sha256'], 'public_theorem_count': len(names),
        'public_theorems': names, 'source_of_record_receipt': rels['receipt'],
        'compile': {'status': 'passed', 'warningAsError': True, 'exit_code': 0,
                    'log': rels.get('compile_log'), 'evidence': rels['receipt'],
                    'note': ('Original recorded successful compiler exit; no standalone compile log was saved.'
                             if 'compile_log' not in rels else 'Original compiler log preserved.')},
        'axiom_audit': axioms, 'axiom_audit_exit_code': 0,
        'selected_existing_native_axiom_audit': selected_native,
        'axiom_audit_source': rels['audit_source'], 'axiom_log': rels['audit_log'],
        'independent_kernel_replay': {'status': 'passed', 'exit_code': 0, 'log': rels['kernel_log']},
        'forbidden_identifier_scan': 'passed', 'resource_override_scan': 'passed',
        'evidence_sha256': evidence,
    }


def validate_source_ledger(module, by_module):
    """Check each recorded source/notes hash without changing its provenance schema."""
    rel = f'Verification/{module.rsplit(".", 1)[-1]}Sources.json'
    ledger = read_json(BASE / rel)
    require(ledger.get('module', ledger.get('new_module')) == module,
            f'Wrong module in source ledger: {rel}')
    if 'source_sha256' in ledger:
        require(ledger['source_sha256'] == by_module[module]['source_sha256'],
                f'Stale module source ledger: {rel}')
    else:
        require(module == 'MURClosure.CreditAdmissionBound',
                f'Missing module identity hash in source ledger: {rel}')
        # This ledger covers native sources and pinned local dependencies;
        # its new-module hash is recorded in the already validated receipt.
        for path, expected_hash in ledger['frozen_local_dependency_sha256'].items():
            require(digest(BASE / path) == expected_hash,
                    f'Stale admission proof dependency: {path}')
    hash_pairs = (
        ('path', 'sha256'), ('source_path', 'source_sha256'),
        ('verification_receipt', 'verification_receipt_sha256'),
        ('notes', 'notes_sha256'), ('notes_path', 'notes_sha256'),
        ('review_path', 'review_sha256'),
        ('native_source_manifest', 'native_source_manifest_sha256'),
        ('credit_growth_receipt', 'credit_growth_receipt_sha256'),
    )
    checked = []

    def walk(value):
        if isinstance(value, dict):
            for path_key, hash_key in hash_pairs:
                if isinstance(value.get(path_key), str) and isinstance(value.get(hash_key), str):
                    path = Path(value[path_key])
                    path = path if path.is_absolute() else BASE / path
                    require(path.is_file() and digest(path) == value[hash_key],
                            f'Stale provenance artifact in {rel}: {path}')
                    checked.append({'path': value[path_key], 'sha256': value[hash_key]})
            for child in value.values():
                walk(child)
        elif isinstance(value, list):
            for child in value:
                walk(child)

    walk(ledger)
    return {'module': module, 'path': rel, 'sha256': digest(BASE / rel),
            'module_source_sha256': by_module[module]['source_sha256'],
            'recorded_path_hashes_checked': checked}


def make_readme(records, compile_order, verified_order, diagnostic, promotion_diagnostic,
                floor_diagnostic, short_diagnostic, veto_diagnostic, fixed_bank_diagnostic):
    rows = '\n'.join(f"| {r['module'].split('.')[-1]} | {r['public_theorem_count']} | {r['group']} |"
                     for r in records)
    order = '\n'.join(f'{i}. `{name}`' for i, name in enumerate(compile_order, 1))
    audited_order = '\n'.join(f'- `{name}`' for name in verified_order)
    check_count = diagnostic['range']['total_tested']
    anchored_count = sum(r['public_theorem_count'] for r in records if r['module'] in ANCHORED)
    promotion_count = sum(r['public_theorem_count'] for r in records if r['module'] in PROMOTION)
    short_count = sum(r['public_theorem_count'] for r in records if r['module'] in SHORT_WINDOW_POSITION)
    veto_count = sum(r['public_theorem_count'] for r in records if r['module'] in VETO_ENERGY)
    admission_count = sum(r['public_theorem_count'] for r in records if r['module'] in ADMISSION_TRANSPORT)
    short_rows = '\n'.join(
        f"| {p['M']:,} | {p['supply']:,} | "
        f"{p['metrics']['prior_whole_cap']['guarded_combined_cap']:,} | "
        f"{p['metrics']['combined_cap']['guarded_combined_cap']:,} | "
        f"{p['metrics']['combined_cap']['supply_minus_guarded_cap']:,} |"
        for p in short_diagnostic['points'])
    veto_rows = '\n'.join(
        f"| {p['M']:,} | {p['supply']:,} | "
        f"{p['metrics']['previous_cap']['guarded_combined_cap']:,} | "
        f"{p['metrics']['combined_cap']['guarded_combined_cap']:,} | "
        f"{p['metrics']['combined_cap']['supply_minus_guarded_cap']:,} |"
        for p in veto_diagnostic['points'])
    fixed_bank_rows = '\n'.join(
        f"| {p['M']:,} | {p['supply']:,} | {p['current_grouped_promotion_cap']:,} | "
        f"{p['ideal_guarded_promotion_cap']:,} | {p['supply_minus_ideal_cap']:,} |"
        for p in fixed_bank_diagnostic['points'])
    total_count = sum(r['public_theorem_count'] for r in records)
    module_count = len(records)
    return f'''# MUR source admission, native credit bounds, and exact frame transport supplement

This replacement preserves the prior two-module supplement (**28** public
theorems), six-module raster continuation (**100**), five-module anchored
continuation (**{anchored_count}**), and five-module quantitative promotion
continuation (**{promotion_count}**), and four-module short-window/physical-position
continuation (**{short_count}**), and six-module veto/energy continuation
(**{veto_count}**): **374** prior audited theorems remain in their original six
groups and twenty-eight modules. The new source-admission and frame-transport
group adds **{admission_count}**, giving **{total_count}** audited public theorems in
**{module_count}** modules. The seven evidence groups remain
separate in the verification JSON. These counts concern public theorem
declarations, not definitions or every historical dependency.

| Module | Public theorems | Evidence group |
|---|---:|---|
{rows}

## Source admission and exact frame transport

`CreditBankGrowth` defines new credit from source r as its actual proper-strike
row minus the old credit union. Insertion adds precisely that disjoint novelty;
the complementary residual loses exactly the same addresses. For residual
count R, inherited row cap b, and novelty count nu, the usable reduction is
the natural truncated expression nu minus (R minus b). Thus the new retained
minimum cap plus usable gain equals the old retained minimum cap. Credit can
be new while still lying inside the inherited cap's existing headroom. Repeated
sources add zero. Finite admission paths telescope exactly, computing each gain
against the bank present at that step. The native earlier-owner sum has the
same balance, and its winner receiver retains an explicit sufficient-gain premise.

`CreditCutoffPromotion` uses the actual native consecutive primes
s.p_next < s.p_after and the native no-intermediate-prime field. The complete
prime bank through s.p_after equals the bank through s.p_next with s.p_after
inserted. Newly admitted proper credit equals the actual reflected least prime
factor row. The generic form retains the square onset; the upper-raster form
derives reflected address positivity from the existing physical product bounds
and uses the composite least-factor square law. Prime-self seeds are excluded.
The exact card increment counts this row once, without assuming that its raw
divisibility strikes are independent. The bank includes every prime through
its cutoff, including two and three, and no cofactor-rank restriction is added.

`CreditAdmissionBound` transports the existing native T11 correlated-owner
estimate through the injective physical map k -> p*k. Earlier lower-source
vetoes vanish because the row already has least-prime owner p. Remaining
reflected vetoes stay on the actual proper-strike carrier and retain their
exact native clock phase and gcd compatibility. Raw proper-strike count minus
their summed counts is a valid lower bound on the new reflected LPF row.
The cutoff identity turns it into a lower bound on actual novel credit, and
subtracting existing cap headroom gives a valid usable-gain floor. Summing these
floors proves that the new earlier-owner cap plus the floor is at most the old
cap. These finite inequalities require no positive novelty assumption, but the
floor can be zero; no all-target surplus estimate is produced.

For M>=3, `MURFrameTransport` handles the separate change from midpoint M to M+d
for every natural d. It partitions the old and new physical upper-prime banks into
retained, removed, and newborn donors. Exact membership and prime-count
formulas keep the minimum/maximum interval clips, including disjoint windows.
The new-bank count plus removals equals the old-bank count plus births.
A retained donor g stays at the same prime address: its radius changes from
g-M to g-(M+d)=(g-M)-d, injectively on the retained bank. Its lower endpoint
changes by exactly 2d. The complete quotient and remainder carry is retained
at every positive modulus, including prime powers; proper-strike transport
keeps both the square onset and translated phase. With A>0, new native winner
membership for a retained donor is equivalent to primality of the actual
shifted lower endpoint. Lower
primality, least-factor ownership, credit, and energy deficits are not inferred
from the old frame.

This continuation adds structural proof and native quantitative inequalities.
It performs no new numerical diagnostic or large enumeration. The preserved
fixed-bank ceiling evidence explains why perfect counting at Q<=31 is
insufficient for the tested receiver. A uniform useful admission estimate,
or a stronger physical bound, is still required. Exact source-bank growth and
exact frame transport keep those remaining quantitative obligations explicit.

## Grouped vetoes, exact pair clocks, and the native energy receiver

`VetoOwnerLedger` assigns each actual exclusion to its least selected veto
source. Those disjoint rows partition the physical exclusion union exactly.
For a chosen block B, only actual earlier sources in T intersect B are grouped;
the grouped raw carrier removes their union, then each remaining veto is
charged on that smaller carrier. The grouped floor is proved no smaller than
the preceding individual-veto floor. An empty block recovers the old floor;
the full actual source block recovers exact single-row owned credit. Full-block
single-row exactness does not make the multi-source pair-ceiling estimate exact.

`VetoCreditBudget` applies those improved floors and smaller grouped pair
ceilings to the same first-selected-credit partition. Its combined floor keeps
the preceding bound, the best grouped single-source bound and the grouped
additive bound by a maximum. The row cap takes a minimum with the preceding cap.
Every earlier owner through the full square horizon is retained, including
arbitrary cofactor ranks; source three keeps its exact aligned low-source
branch. The selected-stage native winner receiver still requires the strict
prescribed-target budget. The improvement is proved for fixed Q; no arbitrary
source-bank monotonicity or universal positive margin is asserted.

`ShortCreditPairClock` closes the earlier formal raw-pair window gap. The
intersection retains both proper square clips, the original lower cofactor,
the collision mask and both native reflected phases at period
lcm(lcm(12,ell),t). For ordered t<=ell, the larger source ell supplies the exact
joint clip; distinct primes ell,t>=5 give period 12*ell*t. Inactive and
nonresonant outer-diagonal rows are handled by separate empty-carrier results.
The exact count is complete periods plus the original-phase remainder.

`GroupedVetoClock` identifies joint avoidance of the chosen actual prime block
with coprimality to its product wheel. Grouped raw rows and remaining vetoes
become exact joint residue windows. Grouped pair intersections allow independent
blocks and use the union of their actual source sets, so a shared prime appears
once. Both square clips and the physical tail remain explicit. The chosen wheel
can grow with B; there is no block-independent small-period bound. These Lean
identities do not certify execution of the separate numerical implementations.

`CayleyChordEnergy` uses the actual Euclidean metric on real two-dimensional
space. It proves the rational chord-energy identity, the insertion-drop law,
and its sign under the stated ordering and interval guards. Sorted finite-bank
refinement cannot increase this energy on the shared physical interval. Boundary
sentinels are retained without adding them to bank cardinality. A strict energy
deficit yields an actual physical radius outside the catalog, with cardinality
preserved under the fixed-M injective Euclidean map. For A>0 and M>=6,
`NativeCayleyEscape` uses common sentinels 0 and M-2 and binds that criterion to
the actual upper-prime radius bank and its native obstruction catalog, giving
a conditional native winner receiver. Its premise is that the actual bank's
energy is strictly below the reflected-nonprime catalog's energy. The strict energy
comparison remains a hypothesis; the coordinate map alone does not produce
extra addresses or a positive deficit. The complete catalog is specified by
reflected nonprimality; its exact definition is not a new independent evaluation
or uniform estimate of that catalog.

The finite `VetoRefinementDiagnostic` keeps the four frozen physical targets,
Q={{5,7,11,13,17,19,23,29,31}}, and the previous target supply. Pilot blocks
through 7, 11 and 13 are retained inside its JSON. The full diagnostic uses
B={{2,3,5,7,11,13}} and checks grouped raw, remaining-veto and pair counts on
selected physical progressions without rerunning the large sieve or testing
reflected primality.

| M | Prime supply | Previous guarded cap | Grouped guarded cap | Supply minus grouped cap |
|---:|---:|---:|---:|---:|
{veto_rows}

The smaller caps remain insufficient for strict positivity at these four
targets. They measure recovered credit and remaining slack; they are not
Goldbach counterexamples or Lean numerical certificates. The diagnostic's
checks, source hashes, pilot results and resource record are preserved.

`FixedBankCeilingDiagnostic` separately reuses the frozen exact qCut31
aggregate counts and reconciles their physical carriers, owner rows and final
source with the current definitions. It performs no fresh full enumeration,
sieve, reflected-primality test or Lean numerical certification. Its ideal row
expression is min(old_b, J minus the exact Q-credit union).

| M | Prime supply | Current grouped guarded cap | Saved exact-Q guarded cap | Supply minus exact-Q cap |
|---:|---:|---:|---:|---:|
{fixed_bank_rows}

Even exact ownership and overlap accounting at this fixed Q cannot make this
particular receiver strict on these four targets while J and old_b are retained.
That conclusion separates the remaining counting overestimate from a deficit
that persists with the exact selected-source union. It does not rule out other
bounds, source support or proof constructions. The historical complete per-owner
qCut31 credit table was not retained: exact aggregate caps are reused from the
frozen original execution, while stored selected exact rows and all later
baseline owner rows are reconciled. This evidential limit is explicit in the
crosswalk and the package receipt. The original anchor verification statuses
remain unchanged.

## Short-window credit and exact physical position

`ShortWindowCredit` keeps the actual cofactor interval, collision mask and
reflected-source square onset. Its raw carrier is the physical collision bank
struck by ell. The exact actual-credit set is that raw carrier minus the union
of earlier-prime cofactor-divisibility vetoes. When ell does not divide E, its
own zero-cofactor veto is proved empty and omitted. Subtracting the sum of veto
counts gives a conservative lower bound; overlapping vetoes can weaken it but
cannot create extra credit. No cofactor-rank cutoff is introduced.

The raw count has period lcm(12,ell), and an individual t-veto has period
lcm(lcm(12,ell),t), with the same physical square-clipped interval and native
source phase. Exact quotient/remainder laws retain the original-phase tail,
including a window shorter than one period. These individual residue identities
require distinct prime outer and reflected sources and the source-square activity
guard. No positive tail is assumed.

`IncorporatedCreditClock` supplies the complementary ell<p case at the existing
joint period D: ell already divides that period. The exact phase-selected
pattern coefficient is counted rather than replaced by an unproved proportional
formula. It preserves the physical square clip and proves the complete-period
lower floor at that original period.

`ShortCreditUnion` assigns each actual credit address to its least selected
source. The resulting rows partition the actual union, including for sparse Q.
Each row receives its individual lower credit minus a conservative sum of raw
pair-intersection ceilings, with natural subtraction applied separately before
summing. Maxima retain the older later-source floor, the incorporated-source
floor and the strongest single-source short estimate without adding overlapping
credit. The new loss cap takes a minimum with the existing row cap and keeps the
low p=3 branch. Its selected-stage receiver still requires a strict target
budget. No monotonicity of the additive or combined approximation under arbitrary
changes to Q is asserted.

`CayleyPhasePosition` fixes the midpoint M and retains the original natural
radius r. It proves the exact unit-circle coordinates

```text
((M^2-r^2)/(M^2+r^2), 2*M*r/(M^2+r^2)),
theta(M,r) = 2*arctan(r/M),
integral_r^s 2*M/(M^2+x^2) dx = theta(M,s)-theta(M,r).
```

For M>0 the radius is recovered exactly, and every finite radius bank preserves
its cardinality under this map. For 0<=r<=M the lifted phase stays in the quarter
arc and preserves radius order. The integral reconstructs that exact position
from its boundary; it is not a stationary-action premise or an increase in
candidate cardinality. Scale M remains part of the address. The separate
variational review records what such a position integral proves and which
additional functional or occupancy statements would still be needed.

The finite `ShortWindowCreditDiagnostic` reuses the four saved target ledgers
and the source bank Q={{5,7,11,13,17,19,23,29,31}}. It evaluates the new arithmetic
without rerunning the large sieve or testing reflected primality. Its exact
progression checks compare raw, veto and pair counts on selected physical rows.
Pair-clock computations remain finite checked arithmetic. The original module's
formal pair ceiling is the actual raw-set intersection cardinality; the new
`ShortCreditPairClock` separately proves its exact clipped residue-window identity.
The original diagnostic and its historical limitation text are preserved unchanged.

| M | Prime supply | Both whole-period caps + final | New combined cap + final | Supply minus new cap |
|---:|---:|---:|---:|---:|
{short_rows}

The smaller caps recover credit missed by complete-period floors, but all four
displayed margins remain nonpositive. These samples do not establish the
uniform strict budget. The complete diagnostic, scripts and checks retain
their external finite-evidence status, separately from the Lean module audits.

## Quantitative promotion continuation

`LastSourceCapacity` charges only actual composite failures inside the native
earlier-clear prime-donor bank. If the final prime source is q, the next prime
is r, q>=5, and H=M-1<r^2, the native consecutive-prime clamp supplies r^2<q^3.
Every failed reflection is therefore q*k with prime q<=k<=floor(H/q). The exact
catalog has cardinality

```text
pi(floor(H/q)) - pi(q-1).
```

The square is counted once, empty intervals use natural subtraction, and prime
seeds admitted by earlier clearance remain candidates. If H<q*r, this capacity
is at most one. If q divides the target 2M, the actual failure set is empty and
the guarded capacity is zero. The final-source reduction does not discard any
higher-rank composite from an earlier-owner row.

`PromotionOwnerLedger` proves the actual candidate bank plus its disjoint earlier
LPF losses equals the full upper prime supply. Target-dividing earlier owners are
pruned with the physical guard proved. Every earlier row retains arbitrary rank,
its original collision cap, the actual owned/collision intersection, and the
union of proper reflected credits. With K the sum of those earlier row minima,

```text
|earlier-clear candidates| + actual earlier losses = pi(2M-3)-pi(M),
actual earlier losses <= K,
K + (if q divides 2M then 0 else pi(floor((M-1)/q))-pi(q-1)) < pi(2M-3)-pi(M)
    implies an actual native strict paired winner.
```

This replaces the earlier two-phase occupancy premise by an explicit quantitative
capacity comparison. It does not assert that comparison for every target.

`ProperCreditClock` connects each actual proper reflected strike to the native
Flicker clock phase and a CRT residue pattern. For outer p>=5 and a later prime
credit source ell>p, the joint period is D=lcm(prior primorial,12), enlarged to
D*ell. The physical cofactor interval is clipped at both the original reciprocal
window and the proper reflected onset ell^2. Its exact credit count is a complete-
period term plus the original-phase finite tail; no reflected primality test or
cofactor-rank restriction enters this formula.

`ProperCreditBudget` takes the maximum of guarded complete-period lower terms
over available credit sources. That maximum is a valid lower bound on the credit
union, so overlapping sources are not added as though disjoint. The resulting
row minimum preserves the previous collision cap and integrates into both the
full upper-bank count and the earlier-owner promotion receiver. A zero complete-
period term leaves the exact partial-period term available.

`SquareHorizonStage` selects the final source directly from the square horizon
for every M>=26: q is the largest prime at or below floor(sqrt(M-1)), and the
native next-prime constructor supplies r with q^2<=M-1<r^2. Its guarded budget
receiver consequently requires no separately supplied evolution-stage object.
The quantitative inequality remains explicit.

The focused producer review records actual carrier restrictions, provider
inequalities, and unretrieved upstream files. It does not treat complete-period
unweighted covariance as a lower bound on a clipped, prime-conditioned physical
carrier. No uniform positive tail margin has been established by this package.

`PromotionCapacityDiagnostic` reuses exactly four beyond-anchor midpoints and
the saved successful credit cutoff plus its predecessor. Actual earlier-clear
candidate counts are {', '.join(f"{p['actual_earlier_clear_candidates']:,}" for p in promotion_diagnostic['points'])};
all four final-source failure counts are zero, while their guarded catalogs each
have capacity one. At cutoffs 661,643,5477,5443 the quantitative promotion margins
are {', '.join(str(p['cutoffs'][1]['supply_minus_guarded_cap']) for p in promotion_diagnostic['points'])}.
All predecessor margins fail. Every old frozen supply, loss count, and refined
cap is reproduced exactly; each overlapping credit address is subtracted once.
This is external numerical evidence, not a new Lean finite-prefix certificate.

The period geometry separately shows that the smallest later-source full-period
quotient is already zero at geometric owner 17 for the smaller targets and 19
for the larger targets. Resonance pruning moves the second sample's first
included zero-floor owner from 17 to 19. Actual partial-period credits remain;
whole-period exhaustion does not say that the physical credit set is empty.
The separate `ProperFloorEfficacyDiagnostic` evaluates the proved maximum-floor
cap from these frozen rows without another sieve run, and retains its own finite
evidence status. Its corresponding guarded caps are
{', '.join(f"{p['cutoffs'][1]['guarded_combined_floor_cap']:,}" for p in floor_diagnostic['points'])},
all exceeding their supplies. Thus the exact-union successes do not transfer to
the maximum-single-source whole-period approximation. The missing positive
partial-period and joint-source union contributions remain quantitative work.
Both diagnostics are separate from the module audits.

## Anchored continuation

`AnchoredCosetBisection` uses the user's finite-prefix/symbolic-tail meaning of
bisection. For a frozen periodic residue pattern R modulo D and physical interval
count C(a,n), it proves

```text
C(a,H+tD+r) = C(a,H) + t*|R| + C(a+H,r).
C(a,n) = floor(n/D)*|R| + C(a,n mod D).
Delta(a,n) = D*C(a,n) - n*|R|.
Delta(a,tD) = 0, and |Delta(a,n)| <= D*|R| for D>0.
```

The arbitrary anchor H and each actual starting phase are preserved. Native
owned rows use the prior-primorial totient as their complete-period mass;
collision clocks retain their clipped tails. Intersections use one canonical
pattern modulo the least common multiple, with the actual joint cardinality.
An incidental two-halves identity is named separately. These formulas do not
make primes periodic or transport a changing owner set as though it were fixed.

`JointPlacementCredit` composes that joint-pattern identity with the complete
upper-bank ledger. It counts the actual owned/phase intersection and proves its
partition into aligned prime donors and rejected composite reflections. Proper
prime-source credits retain their square onset and physical divisibility guard.
Credits from several sources are combined as a union before subtraction, so
overlaps are credited once. The refined aggregate cap takes a minimum with the
previous cap, preserving the established bound. More certified credit sources
cannot weaken it. These are exact partitions and proved bounds; a uniform
strict global surplus has not been established.

`FractionalFrameShear` retains full native quotient, remainder, coset, and borrow
coordinates. The native zero-factorial anchor is modulus one, with address
(n,0). A simultaneous target and lower-address shift preserves the opposite
complete FTDM sample. Fractional frames require exact integral divisibility;
the denominator-12 example also preserves the parity guard. Translating a
coordinate does not prove the moved endpoint prime. The common-bank two-frame
success/failure ledger is exact; its witness receivers require a strict actual
failure-union bound.

`FullWaveGap` reads all prime addresses on the native physical wave
`[q*W,(q+1)*W)`, including the prime prefix. It separates a prime-free full wave
from a fixed-target MUR wave with no paired winner. Whole-wave placement inside
an open prime gap retains both excluded endpoints and grid alignment; a gap-width
threshold by itself does not locate a first blocked wave. Its paired accounting
retains the full loss set and the hypotheses of the native lower frame.

`NativePromotionMUR` reuses the existing native last-source square-stop rule.
On a bank of actual prime donors whose reflections clear earlier owners and lie
strictly below the next square frontier, failures occupy just the target residue
of the remaining source, with its prime-self exception retained. Two distinct
occupied donor phases therefore give an actual native paired winner. The module
includes an upper-raster specialization with the physical guards proved. It does
not assume the reflected endpoints are prime, and it does not yet prove the
two-phase occupancy condition for every residual target.

The existing Pn+1 and Coset Universal rules are present and directly applicable.
The native lighthouse gives exact reciprocal obstruction-prefix differences and
complete-period conservation, and reconstructs the next wheel from physical old
wave addresses. The current factorial ladder gives complete incorporated-wheel
tiles; full Wave-0 prime generation still retains every prime below the old
factorial anchor, including external owners. The remaining quantified task is
paired occupancy in each prescribed clipped target window. The two native
applicability audits check **18 existing declarations across 9 native modules**;
these are separate evidence, not additions to the {total_count} supplement theorems.

The compiled baseline provides all even targets through **4,194,304**. The
retrieved current `Stage23DonorWindow` source provides the stronger unconditional
prefix through **223,093,290**, equivalently midpoints through **111,546,645**.
The latter is actual theorem source, not only a tracker statement, but has not
been independently replayed here. Its direct MovingDonorWindow and
PrimorialWaveStage19 sources have now been retrieved, and their current missing
dependency frontier is BitmapRemainder, PrimorialWaveBank, and PeanoCofactorBand.
The new anchored laws preserve any supplied anchor and do not replace that
stronger stated prefix with an older cutoff.

Stage23 also proves unbounded successful copies and unbounded copies where all
sixteen old donor distances are blocked, in every multiplier class. This limits
transport of that fixed bank; it does not assert a Goldbach counterexample.
The existing promotion rules, new donors, and quantitative supply/credit control
are incorporated into the all-target tail argument. The five retrieved native
files under `reference_only/anchor_update/` retain source-only status; their
observed URLs and exact hashes are preserved in their manifest.

When supplied, `AnchoredJointCreditDiagnostic` includes its C++ source, Python
runner, and JSON output. It is finite numerical evidence, kept separate from
the Lean audits. Its anchor-provider and limitation fields are retained rather
than interpreted as a universal closure certificate.

## Exact native upper-bank identity

For `A > 0` and `M >= 3`, let `D = C(M)` be the native FTDM raster prime bank
in `[M+1, 2M-3]`. Let `W` be `frameWinners A (2*M)` restricted to `a < M`.
The compiled theorem `murUpperPrimeBank_fullPven_balance` proves

```text
|W| + sum_(p prime, p <= floor(sqrt(M-1)), p not dividing 2M)
          |alignedOwnedPvenCofactors (2M) D 3 (M-1) p|
    = pi(2M-3) - pi(M).
```

This is an exact finite-set identity. The reflection `g -> 2M-g` identifies
successful upper-bank donors with native lower representatives. The prime
midpoint `M+M` is excluded by this strict bank; a zero strict-bank count does
not rule out a midpoint pair. The generic raster lemmas also cover clipped
segments, including `[N,N^2]`, with the hypotheses in their Lean signatures.

The full LPF owner cutoff is `sqrt(M-1)`. Every composite rank is retained:
semiprimes, squares, higher powers, and products with more prime factors.
There is no cubic cutoff or omitted residual-composite hypothesis in the
full ledger. Distinct least-prime owners give disjoint losses. Native owned
composite Pven rows exclude the prime head and begin at `p^2`.

For prime `p`, the exact cofactor window for products in `[L,U]` is
`[max(p,ceilDiv(L,p)), floor(U/p)]`, with coprimality against the prior primorial.
Multiplication by `p` is injective; donor reflection is injective on the actual
bounded product set. The bridge proves physical set and cardinal equalities,
including the exact decomposition into aligned losses and nonaligned excess.
The `pi` difference for prime cofactors is a slice of this arbitrary-rank row,
not a replacement for its composite cofactors. Target-dividing owners are
removed only under proved conditions; the concrete upper bank has seed absence
automatically because every owner lies below the donor interval.

## Collision refinement and remaining closure obligation

`SixFamilyCollision` counts clipped cofactor residues modulo 12, including both
interval tails. For prime sources at least 5 and sufficiently high prime donors,
the owned and collision caps combine as their minimum. Even target families
divisible by 3 have four compatible unit residues; the other even families have
two. The full phase-dependent clock count is preserved, rather than replacing it
with only a residue proportion.

For the concrete upper bank, `UpperRasterCollision` assumes `M >= 6`, so every
donor is at least 7. It retains the source-3 row at its **exact aligned count**;
source 2 is excluded by target divisibility. All nonresonant owners through the
full square cutoff are included. With `A_p` the aligned row, `O_p` the full owned
row count, and `C_p` the exact clipped collision clock, the compiled bound is

```text
B = A_3 (when source 3 is present) + sum_(other retained owners p>=5) min(O_p,C_p)
sum A_p <= B <= sum O_p.
pi(2M-3) - pi(M) - B <= |W|.       (Natural-number subtraction.)
```

The final native receiver explicitly assumes `B < pi(2M-3)-pi(M)`. No theorem
here establishes that strict inequality for every target. This separates the
proved full-rank accounting and cap from the remaining global surplus argument.
`TargetedNativeBudget` also preserves seed-aware alternatives for general banks;
its conditional budget receivers do not assert an unconditional positive margin.

The included Python/JSON diagnostic tests {check_count} finite targets and is
separate from Lean proof evidence. It reports no ledger mismatch or upper-bound
violation in its tested range, and records targets where this cap does not yield
a positive margin. For example, at `M=271`, the unrestricted bound 192 tightens
to owned count 78 and refined cap 41; actual aligned losses are 32 and prime
supply is 41. The exact ledger leaves 9 strict winners, while this cap alone
gives a zero lower bound. Thus the diagnostic checks the implementation and
measures cap slack; it is not a universal closure proof. The measured
owned/collision intersection in that earlier diagnostic was measurement only.
The new JointPlacementCredit module separately proves the actual intersection
and credit laws; numerical ranges still do not constitute an all-target proof.

## Audit scope and preserved evidence

Every public theorem in the {module_count} listed modules is matched by full declaration
name against the saved audit source and its successful output. Dependencies are
limited to `propext`, `Classical.choice`, and `Quot.sound`. All {module_count} modules have
recorded successful warning-as-error compilation and independent `leanchecker`
replay. For NativePvenCofactor and UpperRasterMUR, the original receipt records
the successful compiler exit; no standalone compilation log was saved. Their
actual axiom and independent replay logs are included. Original receipts are
preserved byte for byte; normalized evidence and hashes are in the package JSON.
The CreditAdmissionBound audit additionally checks two existing native T11
declarations. They are recorded separately from its eight new public theorems
and from the {total_count}-theorem total; no new full native-module replay is claimed.

The source hygiene check applies to these {module_count} modules. The prior two-module
repair replaced its three forbidden tactic calls with structural Nat proofs.
Unchanged historical imported files may contain ordinary decision tactics or
resource overrides; no transitive source-hygiene claim is made. Including other
MURClosure source dependencies does not mean they were freshly recompiled in
this continuation. `Verified_Modules.txt` lists precisely these {module_count} modules.

The earlier taxonomy adapter remains ancillary: it proves the twelve composite
Fine-14 possibilities for even `E >= 4`. The user clarified thirteen nonunit
ExactSpecies, five prime subfamilies with `P_Lower={{2,3,5}}`, and six even target
subfamilies. The 36-cell data is retained jointly with target rail and source
profile; the twelve composite species do not replace the target taxonomy.

Four unchanged native centered-cap modules were separately compiled with
warnings as errors and independently replayed; fourteen principal theorem
audits are preserved. Their competing coefficient caps 16,9,8,18,10,9 retain a
strict phase-mass hypothesis. Eight architecture/Pven declarations were audited
against the previously compiled native baseline. The historical reported
`full_MUR_success` dependency on `sorryAx` remains unresolved because the exact
historical body has not been recovered. These new lemmas do not repair it.

## Contents and source status

`MURClosure/` contains all local Lean modules to close their local imports.
`Verification/` and the preserved root-level audit files contain source-of-record
receipts, audit sources, replay logs, and the finite diagnostic. The archive
contains no compiled Lean objects or executable binaries.

`native_kernel/` preserves the unchanged source manifest and the 141-module
baseline previously compiled in this session. Newer native files under
`reference_only/` were inspected but are not thereby independently replayed.
The four files under `verified_centered_cap/` are the explicitly recorded
exception, with their evidence in `centered_cap_replay/`. The shared-kernel
snapshot retains the supplied-folder reconciliation, G2.44 review, and top-level
research/v39 report. `conversations/` retains the source inventory, selected
extracts, and original PDFs.

`reference_only/cayley_update/` includes two current decoder/energy modules
inspected as source without local replay, a CayleyPeanoPromotion copy proved
byte-identical to the previously compiled baseline, and the source research
report. Its manifest preserves these different statuses and the report's
explicit one-newline serialization difference. These source snapshots do not
increase the audited theorem inventory.

`Research_Source_Reconciliation.md` preserves the earlier source reconciliation.
`Research_Raster_Closure_Update.md` preserves the earlier raster continuation.
`Research_Anchored_MUR_Closure_Update.md` preserves the anchored continuation.
`Research_Promotion_MUR_Closure_Update.md` preserves the quantitative promotion
continuation, its exact assumptions, and remaining obligations.
`Research_Short_Window_Credit_Update.md` preserves the short-window credit and
physical-position continuation. `Research_Veto_Energy_Closure_Update.md` preserves
the grouped-veto, exact pair-clock and native energy continuation.
`Research_Source_Admission_Transport_Update.md` records the new source-admission,
native quantitative-bound and frame-transport continuation.
The saved Page is the main research
ledger. The workspace packager and its source-inspection helper are preserved
under `delivery_support/`; paths in original scripts and receipts record the
original workspace and may need adjustment for reproduction.

## Reproduction in a prepared environment

Use Lean **4.36.0**, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and
Mathlib commit `8f0b06a5e55dda386538d4d631fca67d6a523055`. Prepare Mathlib and a
matching compiled native kernel separately, checking its source manifest. Add
the extracted package root and compiled native root to `LEAN_PATH`.

`MURClosure_Compile_Order.txt` and `.json` give a deterministic topological order
computed from the actual included imports. From a prepared Mathlib Lake project,
compile each module in that order with the equivalent of

```sh
lake env lean -R PACKAGE PACKAGE/MURClosure/Module.lean -o PACKAGE/MURClosure/Module.olean -DwarningAsError=true
```

Use absolute paths for `PACKAGE` and the actual source/object paths. The order is:

{order}

The independently audited supplement modules, filtered into the same dependency
order, are:

{audited_order}

Run each `axiom_audit_source` listed in the verification JSON under the same
environment. Replay each listed module with `lake env leanchecker -v MODULE`;
pass a module name, not an object-file path. `Verified_Modules.json` records their
source hashes, audit paths, receipt paths, and evidence group separately from
the complete source-dependency order.

For the centered cap, add `verified_centered_cap` and the compiled native root
to `LEAN_PATH`, then compile in order: `Goldbach.Research.MURTargetSums`,
`Goldbach.Research.ProofPathChecks.PrimorialBisection`,
`Goldbach.Research.ProofPathChecks.ProgressionTargetMoments`, and
`Goldbach.Research.ProofPathChecks.CenteredCompetingCap`. Run the preserved
`CenteredCapAudit.lean` and replay these module names.
'''


def main():
    # Missing work-in-progress artifacts fail before either deliverable is replaced.
    require(isinstance(NATIVE_CAYLEY_ESCAPE_COUNT, int) and NATIVE_CAYLEY_ESCAPE_COUNT > 0,
            'NativeCayleyEscape final audited inventory has not been frozen')
    require(CREDIT_ADMISSION_BOUND_COUNT == 8 and MUR_FRAME_TRANSPORT_COUNT == 18,
            'Source-admission and frame-transport final audits are not frozen')
    required = [RESEARCH / 'page_raster_closure.md', RESEARCH / 'page_anchor_closure.md',
                RESEARCH / 'page_promotion_closure.md',
                RESEARCH / 'page_short_credit_closure.md',
                RESEARCH / 'page_veto_energy_closure.md',
                RESEARCH / 'page_source_admission_transport.md',
                BASE / 'Verification/UpperRasterCollisionAudit.json',
                BASE / 'Verification/UpperRasterCollisionDiagnostic.py',
                BASE / 'Verification/UpperRasterCollisionDiagnostic.json',
                BASE / 'Verification/AnchoredCosetBisectionVerification.json',
                BASE / 'Verification/FractionalFrameShearVerification.json',
                BASE / 'Verification/FullWaveGapAudit.json',
                BASE / 'Verification/JointPlacementCreditVerification.json',
                BASE / 'Verification/NativePromotionMURVerification.json',
                BASE / 'Verification/CosetPromotionApplicability.json',
                BASE / 'Verification/PnPlusOneApplicabilityAudit.json',
                BASE / 'Verification/JointPlacementCreditReview.md',
                BASE / 'Verification/LastSourceCapacityAudit.json',
                BASE / 'Verification/PromotionOwnerLedgerVerification.json',
                BASE / 'Verification/ProperCreditClockVerification.json',
                BASE / 'Verification/ProperCreditBudgetVerification.json',
                BASE / 'Verification/SquareHorizonStageAudit.json',
                BASE / 'Verification/PromotionOccupancyProducerReview.md',
                BASE / 'Verification/PromotionOccupancyProducerReview.json',
                BASE / 'Verification/PromotionMissingSourceSearch.json',
                BASE / 'Verification/PromotionOwnerLedgerReview.md',
                BASE / 'Verification/PromotionCapacityDiagnostic.cpp',
                BASE / 'Verification/PromotionCapacityDiagnostic.py',
                BASE / 'Verification/PromotionCapacityDiagnostic.json',
                BASE / 'Verification/PromotionCapacityDiagnostic.md',
                BASE / 'Verification/ProperFloorEfficacyDiagnostic.py',
                BASE / 'Verification/ProperFloorEfficacyDiagnostic.json',
                BASE / 'Verification/ShortWindowCreditAudit.json',
                BASE / 'Verification/ShortWindowCreditSources.json',
                BASE / 'Verification/IncorporatedCreditClockVerification.json',
                BASE / 'Verification/IncorporatedCreditClockSources.json',
                BASE / 'Verification/ShortCreditUnionVerification.json',
                BASE / 'Verification/ShortCreditUnionSources.json',
                BASE / 'Verification/ShortCreditUnionReview.md',
                BASE / 'Verification/CayleyPhasePositionVerification.json',
                BASE / 'Verification/CayleyPhasePositionSources.json',
                BASE / 'Verification/CayleyVariationalPositionReview.md',
                BASE / 'native_reference/cayley_update/source_manifest.json',
                BASE / 'Verification/ShortWindowCreditDiagnostic.py',
                BASE / 'Verification/ShortWindowCreditDiagnostic.json',
                BASE / 'Verification/ShortWindowCreditDiagnostic.md',
                BASE / 'Verification/VetoRefinementDiagnostic.py',
                BASE / 'Verification/VetoRefinementDiagnostic.cpp',
                BASE / 'Verification/VetoRefinementDiagnostic.json',
                BASE / 'Verification/VetoRefinementDiagnostic.md',
                BASE / 'Verification/FixedBankCeilingDiagnostic.py',
                BASE / 'Verification/FixedBankCeilingDiagnostic.json',
                BASE / 'Verification/FixedBankCeilingDiagnostic.md',
                BASE / 'Verification/VetoRefinementReview.md',
                BASE / 'Verification/CayleyChordEnergyNotes.md',
                BASE / 'Verification/CreditAdmissionSourceCrosswalk.md',
                BASE / 'Verification/MURFrameTransportNotes.md']
    required.extend(BASE / f'Verification/{module.rsplit(".", 1)[-1]}{suffix}'
                    for module in VETO_ENERGY + ADMISSION_TRANSPORT
                    for suffix in ('Verification.json', 'Sources.json'))
    for path in required:
        require(path.is_file() and path.stat().st_size > 0, f'Final evidence is not ready: {path}')
    spec = importlib.util.spec_from_file_location('prior_verifier', BASE / 'delivery_support/verify.py')
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    forbidden = verifier.FORBIDDEN_TOKENS | {
        'omega', 'bv_decide', 'sorryAx', 'ofReduceBool', 'trustCompiler'}
    previous_receipt_path = OUT / 'MUR_Targeted_Flicker_Verification.json'
    require(previous_receipt_path.is_file(), 'The prior revision-6 receipt must be preserved')
    previous_receipt = read_json(previous_receipt_path)
    previous_source_modules = {row['module'] for row in previous_receipt['all_murclosure_sources']}
    modules = {'.'.join(path.relative_to(BASE).with_suffix('').parts): path
               for path in sorted((BASE / 'MURClosure').rglob('*.lean'))
               if not is_exploratory(path) or
               '.'.join(path.relative_to(BASE).with_suffix('').parts) in previous_source_modules}
    require(set(modules) == previous_source_modules | set(ADMISSION_TRANSPORT),
            'Unreviewed new local module or missing preserved source dependency')
    inspected = {module: inspect_source(path, verifier) for module, path in modules.items()}
    compile_order = verifier.order_modules(modules, inspected)
    records = [validate_module(s, inspected, verifier, forbidden) for s in evidence_specs()]
    by_module = {r['module']: r for r in records}
    verified_order = [m for m in compile_order if m in by_module]
    prior_count = sum(by_module[m]['public_theorem_count'] for m in PRIOR)
    raster_count = sum(by_module[m]['public_theorem_count'] for m in CONTINUATION)
    anchored_count = sum(by_module[m]['public_theorem_count'] for m in ANCHORED)
    promotion_count = sum(by_module[m]['public_theorem_count'] for m in PROMOTION)
    short_count = sum(by_module[m]['public_theorem_count'] for m in SHORT_WINDOW_POSITION)
    veto_count = sum(by_module[m]['public_theorem_count'] for m in VETO_ENERGY)
    admission_count = sum(by_module[m]['public_theorem_count'] for m in ADMISSION_TRANSPORT)
    preserved_count = prior_count + raster_count + anchored_count + promotion_count + short_count + veto_count
    total_count = preserved_count + admission_count
    require(prior_count == 28 and raster_count == 100 and anchored_count == 110 and promotion_count == 39,
            'Unexpected evidence-group counts')
    require(preserved_count == 374 and len(PRESERVED_MODULES) == 28 and short_count == 39 and
            veto_count == 52 + NATIVE_CAYLEY_ESCAPE_COUNT,
            'Unexpected preserved revision-6 theorem inventory')
    require(admission_count == 49 and total_count == 423 and len(records) == 32 and len(modules) == 41,
            'Unexpected revision-7 theorem or source-module inventory')
    preserved_inventory_checked = False
    if previous_receipt_path.is_file():
        previous_receipt = read_json(previous_receipt_path)
        previous_records = {r['module']: r for r in previous_receipt['modules']}
        require(previous_receipt['package_revision'] >= 6,
                'Expected the completed revision-6 inventory before revision 7')
        for module in PRESERVED_MODULES:
            require(module in previous_records, f'Missing preserved prior module: {module}')
            for key in ('group', 'source_sha256', 'public_theorem_count', 'public_theorems'):
                require(previous_records[module][key] == by_module[module][key],
                        f'Prior 374-theorem inventory changed: {module}: {key}')
        preserved_inventory_checked = True

    cap_compile = read_json(CAP / 'compile_receipt.json')
    cap_verify = read_json(CAP / 'verification_receipt.json')
    require(len(cap_compile) == 4 and all(r['exit_code'] == 0 and r['source_unchanged'] for r in cap_compile),
            'Invalid centered-cap compile receipt')
    require(cap_verify['principal_axioms']['exit_code'] == 0 and
            cap_verify['principal_axioms']['theorem_count'] == 14 and
            cap_verify['principal_axioms']['only_standard_foundations'],
            'Invalid centered-cap axiom receipt')
    require(all(r['exit_code'] == 0 for r in cap_verify['independent_kernel_replay']),
            'Failed centered-cap replay')
    for row in cap_compile:
        path = CAP / 'modules' / (row['module'].replace('.', '/') + '.lean')
        require(digest(path) == row['source_sha256'], f'Stale centered-cap receipt: {path}')
    architecture_audits = []
    for name in ('NativeArchitectureAudit', 'PvenOwnershipParityAudit'):
        rel = f'Verification/{name}.log'
        log = (BASE / rel).read_text()
        audited = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.S)
        require(len(audited) == 4 and len({a[0] for a in audited}) == 4, f'Invalid {name} coverage')
        for theorem, dependencies in audited:
            require({s.strip() for s in dependencies.split(',') if s.strip()} <= verifier.ALLOWED_AXIOMS,
                    f'Nonstandard native architecture axiom: {theorem}')
        architecture_audits.append({'audit': name, 'declarations': [a[0] for a in audited],
                                   'status': 'passed_against_previously_compiled_baseline', 'log': rel})

    coset_rel = 'Verification/CosetPromotionApplicability.json'
    coset_audit = read_json(BASE / coset_rel)
    require(coset_audit['new_theorem_count'] == 0 and
            coset_audit['selected_existing_native_theorem_count'] == 9 and
            coset_audit['fresh_native_module_replay_count'] == 6,
            'Unexpected Coset promotion audit inventory')
    native_run = coset_audit['native_audit']
    require(native_run['exit_code'] == 0 and native_run['lighthouse_audit']['exit_code'] == 0 and
            all(r['exit_code'] == 0 for r in native_run['independent_native_replays']),
            'Failed Coset promotion native audit or replay')
    require(len(coset_audit['selected_axioms']) == 9 and
            all(set(a) <= verifier.ALLOWED_AXIOMS for a in coset_audit['selected_axioms'].values()),
            'Invalid Coset promotion axiom inventory')
    for rel, expected_hash in coset_audit['raw_audit_artifact_sha256'].items():
        require(digest(BASE / rel) == expected_hash, f'Stale Coset audit artifact: {rel}')
    require(digest(Path(coset_audit['notes']['path'])) == coset_audit['notes']['sha256'],
            'Stale Coset audit notes')
    for row in coset_audit['sources']:
        require(digest(Path(row['path'])) == row['sha256'], f'Stale Coset source: {row["path"]}')

    pn_rel = 'Verification/PnPlusOneApplicabilityAudit.json'
    pn_audit = read_json(BASE / pn_rel)
    require(pn_audit['new_theorem_count'] == 0 and pn_audit['selected_native_theorem_count'] == 9 and
            pn_audit['native_modules_replayed'] == 3,
            'Unexpected Pn+1 native audit inventory')
    require(pn_audit['warningAsError_audit_compile']['exit_code'] == 0 and
            pn_audit['axiom_audit']['exit_code'] == 0 and
            pn_audit['independent_kernel_replay']['exit_code'] == 0,
            'Failed Pn+1 native audit or replay')
    require(digest(BASE / pn_audit['audit_source']) == pn_audit['audit_source_sha256'],
            'Stale Pn+1 audit source')
    pn_compile = pn_audit['warningAsError_audit_compile']
    require(digest(BASE / pn_compile['log']) == pn_compile['log_sha256'], 'Stale Pn+1 audit log')
    require(len(pn_audit['axiom_audit']['declarations']) == 9 and
            all(set(r['axioms']) <= verifier.ALLOWED_AXIOMS
                for r in pn_audit['axiom_audit']['declarations']), 'Invalid Pn+1 axiom inventory')
    for row in pn_audit['sources']:
        require(digest(BASE / row['source_path']) == row['source_sha256'],
                f'Stale Pn+1 native source: {row["source_path"]}')
        replay = row['kernel_replay']
        require(replay['exit_code'] == 0 and digest(BASE / replay['log']) == replay['log_sha256'],
                f'Stale Pn+1 replay evidence: {replay["log"]}')
    review = pn_audit['independent_mathematical_review']
    require(digest(BASE / review['path']) == review['sha256'], 'Stale independent joint-credit review')
    native_promotion_audits = [
        {'path': coset_rel, 'sha256': digest(BASE / coset_rel), 'selected_native_theorems': 9,
         'native_modules_replayed': 6, 'new_theorem_count': 0},
        {'path': pn_rel, 'sha256': digest(BASE / pn_rel), 'selected_native_theorems': 9,
         'native_modules_replayed': 3, 'new_theorem_count': 0},
    ]

    diagnostic_rel = 'Verification/UpperRasterCollisionDiagnostic.json'
    diagnostic = read_json(BASE / diagnostic_rel)
    for rel, expected_hash in diagnostic['source_sha256'].items():
        require(digest(BASE / rel) == expected_hash, f'Stale diagnostic source: {rel}')
    require(diagnostic['checks']['ledger_mismatches'] == 0 and
            diagnostic['checks']['upper_bound_violations'] == 0 and
            diagnostic['checks']['ownership_or_slot_bound_violations'] == 0 and
            diagnostic['checks']['clock_formula_matches_enumeration'],
            'Finite diagnostic reported an identity or bound failure')

    anchored_diagnostic_rel = 'Verification/AnchoredJointCreditDiagnostic.json'
    anchored_diagnostic_files = sorted((BASE / 'Verification').glob('AnchoredJointCreditDiagnostic.*'))
    anchored_diagnostic = None
    if anchored_diagnostic_files:
        require((BASE / anchored_diagnostic_rel).is_file(), 'Anchored diagnostic output is not final')
        anchored_diagnostic = read_json(BASE / anchored_diagnostic_rel)
        for rel, expected_hash in anchored_diagnostic['source_sha256'].items():
            require(digest(BASE / rel) == expected_hash, f'Stale anchored diagnostic source: {rel}')
        for extension in ('.py', '.cpp'):
            require((BASE / 'Verification' / ('AnchoredJointCreditDiagnostic' + extension)).is_file(),
                    f'Missing anchored diagnostic reproduction source: {extension}')

    promotion_diagnostic_rel = 'Verification/PromotionCapacityDiagnostic.json'
    promotion_diagnostic = read_json(BASE / promotion_diagnostic_rel)
    require(len(promotion_diagnostic['points']) == 4 and
            all(value is True for value in promotion_diagnostic['checks'].values()),
            'Promotion diagnostic is incomplete or reports a failed check')
    for rel, expected_hash in promotion_diagnostic['source_sha256'].items():
        require(digest(BASE / rel) == expected_hash, f'Stale promotion diagnostic source: {rel}')
    for key in ('frozen_input_sha256', 'diagnostic_sha256'):
        for name, expected_hash in promotion_diagnostic[key].items():
            require(digest(BASE / 'Verification' / name) == expected_hash,
                    f'Stale promotion diagnostic input or script: {name}')
    require(promotion_diagnostic['anchor_provider_status'] == anchored_diagnostic['anchor_provider_status'],
            'Promotion diagnostic changed the anchor verification status')

    floor_diagnostic_rel = 'Verification/ProperFloorEfficacyDiagnostic.json'
    floor_diagnostic = read_json(BASE / floor_diagnostic_rel)
    require(floor_diagnostic['frozen_input'] == 'PromotionCapacityDiagnostic.json' and
            floor_diagnostic['frozen_input_sha256'] == digest(BASE / promotion_diagnostic_rel),
            'Floor diagnostic input differs from frozen promotion diagnostic')
    require(digest(BASE / 'Verification/ProperFloorEfficacyDiagnostic.py') == floor_diagnostic['script_sha256'],
            'Stale floor diagnostic script')
    require(digest(BASE / 'MURClosure/ProperCreditBudget.lean') == floor_diagnostic['proof_source_sha256'],
            'Stale floor diagnostic proof source')
    require(floor_diagnostic['prior_large_sieve_rerun'] is False and len(floor_diagnostic['points']) == 4,
            'Unexpected floor diagnostic scope')
    for point, exact in zip(floor_diagnostic['points'], promotion_diagnostic['points']):
        require(point['M'] == exact['M'] and point['supply'] == exact['supply'],
                'Floor diagnostic physical target differs')
        for floor_cut, exact_cut in zip(point['cutoffs'], exact['cutoffs']):
            require(floor_cut['z'] == exact_cut['z'] and
                    floor_cut['exact_union_combined_cap'] == exact_cut['guarded_combined_cap'],
                    'Floor diagnostic comparison differs from frozen exact-union count')

    short_diagnostic_rel = 'Verification/ShortWindowCreditDiagnostic.json'
    short_diagnostic = read_json(BASE / short_diagnostic_rel)
    require(short_diagnostic['frozen_input']['path'] == 'PromotionCapacityDiagnostic.json' and
            short_diagnostic['frozen_input']['sha256'] == digest(BASE / promotion_diagnostic_rel),
            'Short-window diagnostic changed its frozen promotion input')
    require(len(short_diagnostic['points']) == 4 and
            all(value is True for value in short_diagnostic['checks'].values()),
            'Short-window diagnostic is incomplete or reports a failed check')
    require(short_diagnostic['credit_bank'] == [5, 7, 11, 13, 17, 19, 23, 29, 31] and
            short_diagnostic['bank_max'] == 31,
            'Unexpected short-window diagnostic source bank')
    for rel, expected_hash in short_diagnostic['source_sha256'].items():
        require(digest(BASE / rel) == expected_hash, f'Stale short-window diagnostic source: {rel}')
    for name, expected_hash in short_diagnostic['diagnostic_sha256'].items():
        require(digest(BASE / 'Verification' / name) == expected_hash,
                f'Stale short-window diagnostic script: {name}')
    require(short_diagnostic['anchor_provider_status'] == promotion_diagnostic['anchor_provider_status'],
            'Short-window diagnostic changed the anchor verification status')
    for point, frozen in zip(short_diagnostic['points'], promotion_diagnostic['points']):
        require(point['M'] == frozen['M'] and point['supply'] == frozen['supply'],
                'Short-window diagnostic changed a physical target or its supply')

    short_review_rel = 'Verification/ShortCreditUnionReview.md'
    require(by_module['MURClosure.ShortCreditUnion']['source_sha256'] in
            (BASE / short_review_rel).read_text(), 'Short-credit mathematical review is stale')
    cayley_review_rel = 'Verification/CayleyVariationalPositionReview.md'
    cayley_sources_rel = 'Verification/CayleyPhasePositionSources.json'
    cayley_sources = read_json(BASE / cayley_sources_rel)
    require(cayley_sources['source_sha256'] == by_module['MURClosure.CayleyPhasePosition']['source_sha256'],
            'Cayley geometry source ledger is stale')
    require(digest(BASE / cayley_sources['verification_receipt']) ==
            cayley_sources['verification_receipt_sha256'], 'Cayley source-ledger receipt hash differs')
    require(cayley_sources['review_path'] == cayley_review_rel and
            digest(BASE / cayley_review_rel) == cayley_sources['review_sha256'],
            'Cayley geometry review is stale')
    for row in cayley_sources['native_baseline_sources'] + cayley_sources['current_sources']:
        require(digest(BASE / row['path']) == row['sha256'],
                f'Stale Cayley reviewed source: {row["path"]}')
    cayley_root = BASE / 'native_reference/cayley_update'
    cayley_manifest = read_json(cayley_root / 'source_manifest.json')
    cayley_rows = {row['name']: row for row in cayley_manifest}
    require(set(cayley_rows) == set(CAYLEY_SOURCE_NAMES), 'Unexpected Cayley source snapshot inventory')
    for name in CAYLEY_SOURCE_NAMES:
        require(digest(cayley_root / name) == cayley_rows[name]['sha256'],
                f'Stale Cayley snapshot: {name}')
    for name in CAYLEY_SOURCE_NAMES[:2]:
        require(cayley_rows[name]['status'] == 'source_inspected_not_locally_replayed',
                f'Cayley source-only status changed: {name}')
    require(cayley_rows['CayleyPeanoPromotion.lean']['status'] ==
            'byte_identical_to_previously_compiled_native_baseline' and
            digest(cayley_root / 'CayleyPeanoPromotion.lean') ==
            digest(BASE / 'native_kernel/Goldbach/Research/PairedContinuation/CayleyPeanoPromotion.lean'),
            'Cayley baseline-identical source claim differs')

    veto_diagnostic_rel = 'Verification/VetoRefinementDiagnostic.json'
    veto_diagnostic = read_json(BASE / veto_diagnostic_rel)
    require(veto_diagnostic['frozen_input']['path'] == 'ShortWindowCreditDiagnostic.json' and
            veto_diagnostic['frozen_input']['sha256'] == digest(BASE / short_diagnostic_rel),
            'Grouped-veto diagnostic changed its frozen short-window input')
    require(len(veto_diagnostic['points']) == 4 and veto_diagnostic['checks'] and
            all(value is True for value in veto_diagnostic['checks'].values()),
            'Grouped-veto diagnostic is incomplete or reports a failed check')
    require(veto_diagnostic['credit_bank'] == short_diagnostic['credit_bank'] and
            veto_diagnostic['block_threshold'] == 13 and
            veto_diagnostic['requested_block'] == [2, 3, 5, 7, 11, 13],
            'Unexpected grouped-veto source bank or selected block')
    require([row['block_threshold'] for row in veto_diagnostic['pilot']] == [7, 11, 13] and
            all(row['all_grouped_counts_and_vetoes_match_enumeration'] is True
                for row in veto_diagnostic['pilot']), 'Incomplete or failed grouped-veto pilots')
    for rel, expected_hash in veto_diagnostic['source_sha256'].items():
        require(digest(BASE / rel) == expected_hash, f'Stale grouped-veto diagnostic source: {rel}')
    for name, expected_hash in veto_diagnostic['diagnostic_sha256'].items():
        require(digest(BASE / 'Verification' / name) == expected_hash,
                f'Stale grouped-veto diagnostic script: {name}')
    require(veto_diagnostic['anchor_provider_status'] == short_diagnostic['anchor_provider_status'],
            'Grouped-veto diagnostic changed the anchor verification status')
    for point, frozen in zip(veto_diagnostic['points'], short_diagnostic['points']):
        # The frozen stages use different names for the same guarded final row.
        frozen_cap = frozen['metrics']['combined_cap']
        require('guarded_final_capacity' in frozen_cap and 'guarded_last_capacity' not in frozen_cap,
                'Unexpected frozen final-source field schema')
        normalized_frozen_cap = {
            ('guarded_last_capacity' if key == 'guarded_final_capacity' else key): value
            for key, value in frozen_cap.items()
        }
        require(point['M'] == frozen['M'] and point['supply'] == frozen['supply'] and
                point['metrics']['previous_cap'] == normalized_frozen_cap,
                'Grouped-veto diagnostic changed a target, supply, or preceding bound')

    fixed_bank_rel = 'Verification/FixedBankCeilingDiagnostic.json'
    fixed_bank_diagnostic = read_json(BASE / fixed_bank_rel)
    require(fixed_bank_diagnostic['method'] == 'frozen_qCut31_evidence_crosswalk' and
            fixed_bank_diagnostic['fresh_full_enumeration'] is False,
            'Fixed-bank crosswalk changed its reused-evidence status')
    require(len(fixed_bank_diagnostic['points']) == 4 and
            len(fixed_bank_diagnostic['checks']) == 11 and
            all(value is True for value in fixed_bank_diagnostic['checks'].values()),
            'Fixed-bank crosswalk is incomplete or reports a failed check')
    require(fixed_bank_diagnostic['credit_bank'] == veto_diagnostic['credit_bank'] and
            fixed_bank_diagnostic['historical_qcut_index'] == 2 and
            fixed_bank_diagnostic['anchor_provider_status'] == veto_diagnostic['anchor_provider_status'],
            'Fixed-bank crosswalk changed the source bank, historical cutoff or anchor status')
    for name, expected_hash in fixed_bank_diagnostic['frozen_input_sha256'].items():
        require(digest(BASE / 'Verification' / name) == expected_hash,
                f'Stale fixed-bank frozen input: {name}')
    for rel, expected_hash in fixed_bank_diagnostic['source_sha256'].items():
        require(digest(BASE / rel) == expected_hash, f'Stale fixed-bank crosswalk source: {rel}')
    for name, expected_hash in fixed_bank_diagnostic['diagnostic_sha256'].items():
        require(digest(BASE / 'Verification' / name) == expected_hash,
                f'Stale fixed-bank crosswalk script: {name}')
    for row in fixed_bank_diagnostic['evidence_locations']:
        path = BASE / row['path']
        require(digest(path) == row['sha256'], f'Stale fixed-bank evidence location: {path}')
        lines = path.read_text().splitlines()
        require(0 < row['line'] <= len(lines) and
                row['anchor'] in lines[row['line'] - 1] and
                lines[row['line'] - 1].strip() == row['observed_source_line'].strip(),
                f'Fixed-bank evidence anchor differs: {row["path"]}:{row["line"]}')
    for point, frozen in zip(fixed_bank_diagnostic['points'], veto_diagnostic['points']):
        require(point['M'] == frozen['M'] and point['supply'] == frozen['supply'] and
                point['current_grouped_promotion_cap'] ==
                frozen['metrics']['combined_cap']['guarded_combined_cap'],
                'Fixed-bank crosswalk changed a target, supply, or current grouped bound')
        require(point['guarded_final_capacity'] ==
                frozen['metrics']['combined_cap']['guarded_last_capacity'] and
                point['final_owner']['ideal_row_cap'] == 0 and
                point['saved_exact_full_cap'] == point['saved_exact_earlier_cap'] and
                point['ideal_guarded_promotion_cap'] ==
                point['saved_exact_earlier_cap'] + point['guarded_final_capacity'],
                'Fixed-bank final-source reconciliation differs')

    veto_review_rel = 'Verification/VetoRefinementReview.md'
    veto_review = (BASE / veto_review_rel).read_text()
    for module in ('MURClosure.VetoOwnerLedger', 'MURClosure.VetoCreditBudget'):
        require(by_module[module]['source_sha256'] in veto_review,
                f'Grouped-veto mathematical review is stale: {module}')
    veto_energy_sources = [validate_source_ledger(module, by_module) for module in VETO_ENERGY]
    chord_sources_rel = 'Verification/CayleyChordEnergySources.json'
    chord_sources = read_json(BASE / chord_sources_rel)
    require(chord_sources['current_source_provenance']['imported_by_new_module'] is False and
            chord_sources['positive_deficit_produced'] is False,
            'Cayley energy source or conditional-deficit status changed')
    escape_sources_rel = 'Verification/NativeCayleyEscapeSources.json'
    escape_sources = read_json(BASE / escape_sources_rel)
    require(escape_sources['hidden_carrier_identification_hypotheses'] is False and
            escape_sources['positive_energy_deficit_produced'] is False and
            escape_sources['universal_closure_asserted'] is False,
            'Native energy receiver scope or remaining strict-deficit status changed')
    admission_transport_sources = [validate_source_ledger(module, by_module)
                                   for module in ADMISSION_TRANSPORT]
    admission_crosswalk_rel = 'Verification/CreditAdmissionSourceCrosswalk.md'
    frame_sources_rel = 'Verification/MURFrameTransportSources.json'
    frame_sources = read_json(BASE / frame_sources_rel)
    require(frame_sources['old_lower_primality_assumed'] is False and
            frame_sources['new_lower_primality_asserted_unconditionally'] is False and
            frame_sources['full_owner_or_credit_transport_claimed'] is False and
            frame_sources['positive_margin_produced'] is False,
            'Frame transport claims more than the verified physical identities')
    admission_record = by_module['MURClosure.CreditAdmissionBound']
    require(len(admission_record['axiom_audit']) == 8 and
            len(admission_record['selected_existing_native_axiom_audit']) == 2,
            'Admission audit does not separate eight new and two existing native declarations')
    admission_receipt = read_json(BASE / admission_record['source_of_record_receipt'])
    require(admission_receipt['source_crosswalk'] == admission_crosswalk_rel and
            digest(BASE / admission_crosswalk_rel) ==
            'c09ad5db0d1add951d8523336ed3c08facc30881218149f93d1c678fd7834dec',
            'Final native credit-admission source crosswalk changed')

    producer_review_rel = 'Verification/PromotionOccupancyProducerReview.json'
    producer_review = read_json(BASE / producer_review_rel)
    for row in producer_review['sources']:
        require(digest(Path(row['path'])) == row['sha256'], f'Stale producer-review source: {row["path"]}')
    require(digest(Path(producer_review['notes']['path'])) == producer_review['notes']['sha256'],
            'Stale producer-review notes')

    anchor_root = BASE / 'native_reference/anchor_update'
    anchor_manifest = [row for name in ANCHOR_MANIFEST_NAMES
                       for row in read_json(anchor_root / name)]
    anchor_rows = {row.get('name', row.get('file')): row for row in anchor_manifest}
    require(set(ANCHOR_SOURCE_NAMES) <= set(anchor_rows), 'Incomplete anchor source manifest')
    for name in ANCHOR_SOURCE_NAMES:
        require(digest(anchor_root / name) == anchor_rows[name]['sha256'],
                f'Stale anchor source manifest: {name}')

    source_inventory = [dict(module=m, path=modules[m].relative_to(BASE).as_posix(),
                             source_sha256=inspected[m]['sha256'], imports=inspected[m]['imports'])
                        for m in compile_order]
    receipt = {
        'recorded_date': '2026-11-25', 'package_revision': 7,
        'lean_version': '4.36.0', 'lean_commit': '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9',
        'mathlib_commit': '8f0b06a5e55dda386538d4d631fca67d6a523055',
        'prior_supplement': {'modules': list(PRIOR), 'public_theorem_count': prior_count},
        'raster_continuation': {'modules': list(CONTINUATION), 'public_theorem_count': raster_count},
        'anchored_continuation': {'modules': list(ANCHORED), 'public_theorem_count': anchored_count},
        'promotion_continuation': {'modules': list(PROMOTION), 'public_theorem_count': promotion_count},
        'short_window_position_continuation': {
            'modules': list(SHORT_WINDOW_POSITION), 'public_theorem_count': short_count},
        'veto_energy_continuation': {
            'modules': list(VETO_ENERGY), 'public_theorem_count': veto_count},
        'source_admission_transport_continuation': {
            'modules': list(ADMISSION_TRANSPORT), 'public_theorem_count': admission_count},
        'preserved_prior_audited_inventory': {
            'public_theorem_count': preserved_count, 'module_count': len(PRESERVED_MODULES),
            'original_group_count': 6, 'source_and_declaration_inventory_unchanged': preserved_inventory_checked},
        'this_continuation': {'group': 'source_admission_transport_continuation',
                              'modules': list(ADMISSION_TRANSPORT), 'public_theorem_count': admission_count},
        'new_public_theorem_count': admission_count,
        'total_audited_public_theorem_count': total_count,
        'modules': records, 'deterministic_verified_module_order': verified_order,
        'all_murclosure_source_compile_order': compile_order, 'all_murclosure_sources': source_inventory,
        'scope': f'{len(records)} supplement modules, preserving prior (28), raster (100), anchored (110), quantitative promotion (39), short-window/physical-position (39), and veto/energy (58) inventories in their six groups. The separate source-admission/frame-transport continuation adds {admission_count}. Native dependencies reuse the previously compiled 141-module baseline. Other included local source dependencies are not claimed freshly recompiled here. No uniform positive admission, Goldbach/MUR margin, or strict all-target energy deficit is proved.',
        'taxonomy_naming': 'User clarified 13 nonunit ExactSpecies, five prime subfamilies with P_Lower={2,3,5}, and six even subfamilies. The twelve-composite subset for even E>=4 is ancillary. The 36-cell label is additional joint data, not a replacement for the six target rails.',
        'new_source_forbidden_identifiers': sorted(forbidden),
        'source_hygiene_scope': f'The {len(records)} audited supplement modules only. Historical imported files may use ordinary decision tactics and resource overrides; no transitive LAW-5 source-compliance claim.',
        'centered_cap_replay': {'compile': cap_compile, 'verification': cap_verify,
                                'scope': 'Four unchanged native modules, fourteen principal theorem audits, independent kernel replay. Strict phase-mass surplus remains a hypothesis.'},
        'native_architecture_audits': architecture_audits,
        'native_promotion_applicability_audits': native_promotion_audits,
        'newest_native_sources': 'Seven newer strike modules and G2.44: source inspected and tracker-reported compiled, not independently replayed here. Four centered-cap modules were separately replayed as recorded.',
        'anchor_update_sources': {'status': 'retrieved_source_only_not_independently_kernel_replayed',
                                  'sources': [anchor_rows[name] for name in ANCHOR_SOURCE_NAMES],
                                  'included_files': list(ANCHOR_SOURCE_NAMES) + list(ANCHOR_MANIFEST_NAMES),
                                  'transfer_intermediates_included': False},
        'anchor_evidence': {'compiled_native_even_prefix': 4194304,
                            'latest_source_even_prefix': 223093290,
                            'latest_source_midpoint_prefix': 111546645,
                            'latest_source_status': 'Stage23DonorWindow and both direct provider sources retrieved, not locally replayed; current missing provider frontier is BitmapRemainder, PrimorialWaveBank, and PeanoCofactorBand.',
                            'preserved_anchor_law': 'Any H is retained in the exact prefix + complete periods + physical tail identity.',
                            'fixed_donor_bank_limit': 'Stage23 also supplies unbounded blocked copies for all sixteen old donors in each multiplier class; this is not a Goldbach counterexample.'},
        'parity_scope': 'Pven ownership and exact odd-radius cardinality laws audited. Prefix parity formulas are derived identities, not newly added Lean lemmas.',
        'historical_full_MUR_success': 'Reported sorryAx dependency remains unresolved; exact historical body not recovered.',
        'finite_collision_diagnostic': {'path': diagnostic_rel, 'sha256': digest(BASE / diagnostic_rel),
                                         'script_sha256': digest(BASE / 'Verification/UpperRasterCollisionDiagnostic.py'),
                                         'status': diagnostic['status'], 'checks': diagnostic['checks'],
                                         'range': diagnostic['range'], 'formal_proof': False},
        'research_update': {'path': 'Research_Source_Admission_Transport_Update.md',
                            'sha256': digest(RESEARCH / 'page_source_admission_transport.md')},
        'preserved_veto_energy_research_update': {'path': 'Research_Veto_Energy_Closure_Update.md',
                            'sha256': digest(RESEARCH / 'page_veto_energy_closure.md')},
        'preserved_short_window_research_update': {'path': 'Research_Short_Window_Credit_Update.md',
                            'sha256': digest(RESEARCH / 'page_short_credit_closure.md')},
        'preserved_promotion_research_update': {'path': 'Research_Promotion_MUR_Closure_Update.md',
                            'sha256': digest(RESEARCH / 'page_promotion_closure.md')},
        'preserved_anchored_research_update': {'path': 'Research_Anchored_MUR_Closure_Update.md',
                                              'sha256': digest(RESEARCH / 'page_anchor_closure.md')},
        'preserved_raster_research_update': {'path': 'Research_Raster_Closure_Update.md',
                                            'sha256': digest(RESEARCH / 'page_raster_closure.md')},
        'finite_promotion_capacity_diagnostic': {
            'path': promotion_diagnostic_rel, 'sha256': digest(BASE / promotion_diagnostic_rel),
            'status': promotion_diagnostic['status'], 'formal_proof': False,
            'checks': promotion_diagnostic['checks'],
            'source_sha256': promotion_diagnostic['source_sha256'],
            'reproduction_source_sha256': promotion_diagnostic['diagnostic_sha256'],
            'first_saved_success_margins': [p['cutoffs'][1]['supply_minus_guarded_cap']
                                           for p in promotion_diagnostic['points']],
        },
        'finite_complete_period_floor_diagnostic': {
            'path': floor_diagnostic_rel, 'sha256': digest(BASE / floor_diagnostic_rel),
            'script_sha256': floor_diagnostic['script_sha256'],
            'status': floor_diagnostic['status'], 'formal_proof': False,
            'checks': floor_diagnostic['checks'],
            'guarded_floor_caps_at_saved_success_cutoffs': [
                p['cutoffs'][1]['guarded_combined_floor_cap'] for p in floor_diagnostic['points']],
            'margins_at_saved_success_cutoffs': [
                p['cutoffs'][1]['supply_minus_floor_cap'] for p in floor_diagnostic['points']],
            'scope_distinction': 'Exact-union promotion succeeds at the four saved cutoffs; the maximum-single-source complete-period approximation does not. Positive partial-period and multi-source union contributions remain quantitatively necessary for these samples.',
        },
        'promotion_source_review': {
            'path': producer_review_rel, 'sha256': digest(BASE / producer_review_rel),
            'status': producer_review['status'],
            'additional_provider_search': 'Verification/PromotionMissingSourceSearch.json',
            'new_proof_modules_from_review': 0,
        },
        'finite_short_window_credit_diagnostic': {
            'path': short_diagnostic_rel, 'sha256': digest(BASE / short_diagnostic_rel),
            'status': short_diagnostic['status'], 'formal_proof': False,
            'credit_bank': short_diagnostic['credit_bank'],
            'checks': short_diagnostic['checks'], 'resources': short_diagnostic['resources'],
            'source_sha256': short_diagnostic['source_sha256'],
            'reproduction_source_sha256': short_diagnostic['diagnostic_sha256'],
            'guarded_combined_caps': [p['metrics']['combined_cap']['guarded_combined_cap']
                                     for p in short_diagnostic['points']],
            'guarded_margins': [p['metrics']['combined_cap']['supply_minus_guarded_cap']
                                for p in short_diagnostic['points']],
            'limitations': short_diagnostic['limits'],
        },
        'finite_grouped_veto_diagnostic': {
            'path': veto_diagnostic_rel, 'sha256': digest(BASE / veto_diagnostic_rel),
            'status': veto_diagnostic['status'], 'formal_proof': False,
            'credit_bank': veto_diagnostic['credit_bank'],
            'selected_block': veto_diagnostic['requested_block'],
            'block_threshold': veto_diagnostic['block_threshold'],
            'embedded_pilot_thresholds': [r['block_threshold'] for r in veto_diagnostic['pilot']],
            'checks': veto_diagnostic['checks'], 'resources': veto_diagnostic['resources'],
            'source_sha256': veto_diagnostic['source_sha256'],
            'reproduction_source_sha256': veto_diagnostic['diagnostic_sha256'],
            'guarded_combined_caps': [p['metrics']['combined_cap']['guarded_combined_cap']
                                     for p in veto_diagnostic['points']],
            'guarded_margins': [p['metrics']['combined_cap']['supply_minus_guarded_cap']
                                for p in veto_diagnostic['points']],
            'limitations': veto_diagnostic['limits'],
        },
        'finite_fixed_bank_ceiling_crosswalk': {
            'path': fixed_bank_rel, 'sha256': digest(BASE / fixed_bank_rel),
            'status': fixed_bank_diagnostic['status'],
            'method': fixed_bank_diagnostic['method'], 'formal_proof': False,
            'fresh_full_enumeration': False,
            'credit_bank': fixed_bank_diagnostic['credit_bank'],
            'checks': fixed_bank_diagnostic['checks'],
            'resources': fixed_bank_diagnostic['resources'],
            'frozen_input_sha256': fixed_bank_diagnostic['frozen_input_sha256'],
            'source_sha256': fixed_bank_diagnostic['source_sha256'],
            'reproduction_source_sha256': fixed_bank_diagnostic['diagnostic_sha256'],
            'ideal_guarded_caps': [p['ideal_guarded_promotion_cap']
                                   for p in fixed_bank_diagnostic['points']],
            'ideal_guarded_margins': [p['supply_minus_ideal_cap']
                                      for p in fixed_bank_diagnostic['points']],
            'remaining_counting_overestimates': [p['remaining_counting_overestimate']
                                                 for p in fixed_bank_diagnostic['points']],
            'scope': fixed_bank_diagnostic['scope'],
            'unverified_or_reused': fixed_bank_diagnostic['unverified_or_reused'],
        },
        'veto_refinement_mathematical_review': {
            'path': veto_review_rel, 'sha256': digest(BASE / veto_review_rel),
            'scope': 'Read-only carrier, overlap, nonregression, and conditional-receiver review; no new theorem declarations.'},
        'veto_energy_source_ledgers': veto_energy_sources,
        'source_admission_transport_source_ledgers': admission_transport_sources,
        'native_credit_admission_source_crosswalk': {
            'path': admission_crosswalk_rel, 'sha256': digest(BASE / admission_crosswalk_rel),
            'selected_existing_native_axiom_audit':
                admission_record['selected_existing_native_axiom_audit'],
            'new_public_theorems_in_module': 8,
            'selected_existing_native_theorems': 2,
            'fresh_native_leaf_replay': False,
            'scope': 'Existing native T11 lower bound and exact clock transported to new reflected-LPF admission and usable gain. The two existing native axiom checks are separate from the new public-theorem count.'},
        'mur_frame_transport_notes': {
            'path': frame_sources['notes'], 'sha256': frame_sources['notes_sha256'],
            'source_ledger': frame_sources_rel,
            'source_ledger_sha256': digest(BASE / frame_sources_rel),
            'scope': 'Fixed physical upper donor, exact retained/removed/newborn banks and radius, endpoint, quotient and phase transport; shifted lower primality and full owner/credit transport are not asserted.'},
        'new_numerical_diagnostics_this_continuation': 0,
        'cayley_chord_energy_notes': {
            'path': chord_sources['notes'], 'sha256': chord_sources['notes_sha256'],
            'source_ledger': chord_sources_rel,
            'source_ledger_sha256': digest(BASE / chord_sources_rel),
            'scope': 'Selected chord and insertion identities proved in the local audited module; the wider current native source remains source-only. Strict energy deficit is a hypothesis.'},
        'native_cayley_escape_notes': {
            'path': escape_sources['notes'], 'sha256': escape_sources['notes_sha256'],
            'source_ledger': escape_sources_rel,
            'source_ledger_sha256': digest(BASE / escape_sources_rel),
            'scope': 'Actual upper-prime radius bank and complete reflected-nonprime catalog identified with native frame winners. Energy deficit is explicit; catalog definition does not independently establish a uniform strict comparison.'},
        'short_credit_mathematical_review': {
            'path': short_review_rel, 'sha256': digest(BASE / short_review_rel),
            'scope': 'Read-only carrier/overlap review; no new theorem declarations.'},
        'cayley_variational_position_review': {
            'path': cayley_review_rel, 'sha256': digest(BASE / cayley_review_rel),
            'scope': 'Exact fixed-frame position and phase integral; source review does not imply new cardinal surplus or a stationary-action closure proof.'},
        'cayley_geometry_source_ledger': {
            'path': cayley_sources_rel, 'sha256': digest(BASE / cayley_sources_rel),
            'source_snapshots': [cayley_rows[name] for name in CAYLEY_SOURCE_NAMES],
            'included_files': list(CAYLEY_SOURCE_NAMES) + ['source_manifest.json'],
            'newly_replayed_native_modules': 0,
            'scope': 'Two current Lean modules are source-only; one source matches the previously compiled baseline exactly; the research report preserves its explicit serialization note.'},
    }
    if anchored_diagnostic is not None:
        receipt['finite_anchored_joint_diagnostic'] = {
            'path': anchored_diagnostic_rel, 'sha256': digest(BASE / anchored_diagnostic_rel),
            'source_sha256': anchored_diagnostic['source_sha256'],
            'status': anchored_diagnostic.get('status', 'Finite diagnostic only'),
            'reproduction_source_sha256': {
                path.name: digest(path) for path in anchored_diagnostic_files
                if path.suffix in {'.py', '.cpp'}},
            'formal_proof': False,
        }

    # Validate the complete archive manifest before replacing either output.
    entries = {}

    def add(path, archive_name=None):
        path = Path(path)
        name = archive_name or path.relative_to(BASE).as_posix()
        require(path.is_file(), f'Missing package source: {path}')
        require(path.suffix not in BINARY_SUFFIXES, f'Compiled artifact selected: {path}')
        require(not is_intermediate(path), f'Transfer or temporary artifact selected: {path}')
        if name in entries:
            require(entries[name] == path, f'Archive name collision: {name}')
        entries[name] = path

    for path in modules.values():
        add(path)
    for record in records:
        for rel in record['evidence_sha256']:
            add(BASE / rel)
    for module in ANCHORED + PROMOTION + SHORT_WINDOW_POSITION + VETO_ENERGY + ADMISSION_TRANSPORT:
        for path in sorted((BASE / 'Verification').glob(module.rsplit('.', 1)[-1] + '*')):
            if (path.is_file() and not is_intermediate(path) and
                    not (module in VETO_ENERGY + ADMISSION_TRANSPORT and is_exploratory(path)) and
                    path.suffix in {'.lean', '.log', '.json', '.md', '.txt', '.py'}):
                add(path)
    for pattern in ('CosetPromotionApplicability*', 'PnPlusOneApplicabilityAudit.*',
                    'PnPlusOne*Kernel.log', 'AnchoredJointCreditDiagnosticNotes.md',
                    'PromotionOccupancyProducerReview.*', 'PromotionMissingSourceSearch.json',
                    'ProperFloorEfficacyDiagnostic.*', 'CayleyVariationalPositionReview.*',
                    'VetoRefinementReview.md', 'CreditAdmissionSourceCrosswalk.md'):
        for path in sorted((BASE / 'Verification').glob(pattern)):
            if path.is_file() and not is_intermediate(path) and path.suffix in {'.lean', '.log', '.json', '.md', '.txt', '.py'}:
                add(path)
    for rel in [
        'Verification/NativeArchitectureAudit.lean', 'Verification/NativeArchitectureAudit.log',
        'Verification/PvenOwnershipParityAudit.lean', 'Verification/PvenOwnershipParityAudit.log',
        'Verification/PvenOwnershipParityNotes.md', 'Verification/PvenOwnershipParitySources.json',
        'Verification/PvenParityFiniteCounts.json', 'native_kernel/source_manifest.json',
        'Verification/JointPlacementCreditReview.md',
        'delivery_support/verify.py',
    ]:
        add(BASE / rel)
    for path in sorted((BASE / 'Verification').glob('UpperRasterCollisionDiagnostic.*')):
        require(path.suffix in {'.py', '.json', '.log', '.md', '.txt'}, f'Unexpected diagnostic artifact: {path}')
        add(path)
    for path in anchored_diagnostic_files:
        if path.is_file() and not is_intermediate(path) and path.suffix in {'.cpp', '.py', '.json', '.log', '.md', '.txt'}:
            add(path)
    for path in sorted((BASE / 'Verification').glob('PromotionCapacityDiagnostic.*')):
        require(path.suffix in {'.cpp', '.py', '.json', '.md'}, f'Unexpected promotion diagnostic artifact: {path}')
        add(path)
    for pattern in ('VetoRefinementDiagnostic.*', 'VetoRefinementPilot*',
                    'FixedBankCeilingDiagnostic.*'):
        for path in sorted((BASE / 'Verification').glob(pattern)):
            if (path.is_file() and not is_intermediate(path) and not is_exploratory(path) and
                    path.suffix in {'.cpp', '.py', '.json', '.log', '.md', '.txt'}):
                add(path)
    for path in sorted((BASE / 'native_kernel').rglob('*.lean')):
        add(path)
    for path in sorted((BASE / 'native_reference/latest_strikes').rglob('*')):
        if path.is_file() and not is_intermediate(path) and path.suffix not in BINARY_SUFFIXES:
            add(path, 'reference_only/latest_strikes/' + path.relative_to(BASE / 'native_reference/latest_strikes').as_posix())
    cubic = BASE / 'native_reference/CubicStrikeGPFPeelAndRungCover.lean'
    add(cubic, 'reference_only/CubicStrikeGPFPeelAndRungCover.lean')
    for name in ANCHOR_SOURCE_NAMES + ANCHOR_MANIFEST_NAMES:
        add(anchor_root / name, 'reference_only/anchor_update/' + name)
    for name in CAYLEY_SOURCE_NAMES + ('source_manifest.json',):
        add(cayley_root / name, 'reference_only/cayley_update/' + name)
    for row in cap_compile:
        rel = row['module'].replace('.', '/') + '.lean'
        add(CAP / 'modules' / rel, 'verified_centered_cap/' + rel)
    add(CAP / 'modules/CenteredCapAudit.lean', 'verified_centered_cap/CenteredCapAudit.lean')
    for path in sorted(CAP.iterdir()):
        if path.is_file() and not is_intermediate(path) and path.suffix in {'.json', '.log', '.py'}:
            add(path, 'centered_cap_replay/' + path.name)
    for path in sorted((RESEARCH / 'user_shared_kernel').rglob('*')):
        if path.is_file() and not is_intermediate(path) and path.suffix in {'.lean', '.json', '.md', '.MD', '.txt', '.py'}:
            add(path, 'reference_only/user_shared_kernel/' + path.relative_to(RESEARCH / 'user_shared_kernel').as_posix())
    for path in sorted((RESEARCH / 'user_conversations').rglob('*')):
        if path.is_file() and not is_intermediate(path) and path.suffix in {'.pdf', '.txt', '.json'}:
            add(path, 'conversations/' + path.relative_to(RESEARCH / 'user_conversations').as_posix())
    add(RESEARCH / 'page_reconciliation.md', 'Research_Source_Reconciliation.md')
    add(RESEARCH / 'page_raster_closure.md', 'Research_Raster_Closure_Update.md')
    add(RESEARCH / 'page_anchor_closure.md', 'Research_Anchored_MUR_Closure_Update.md')
    add(RESEARCH / 'page_promotion_closure.md', 'Research_Promotion_MUR_Closure_Update.md')
    add(RESEARCH / 'page_short_credit_closure.md', 'Research_Short_Window_Credit_Update.md')
    add(RESEARCH / 'page_veto_energy_closure.md', 'Research_Veto_Energy_Closure_Update.md')
    add(RESEARCH / 'page_source_admission_transport.md', 'Research_Source_Admission_Transport_Update.md')
    add(Path(__file__).resolve(), 'delivery_support/package_targeted.py')

    for module, info in inspected.items():
        for dependency in info['imports']:
            if dependency.startswith('MURClosure.') or dependency == 'Mathlib' or dependency.startswith('Mathlib.'):
                continue
            native_rel = 'native_kernel/' + dependency.replace('.', '/') + '.lean'
            require(native_rel in entries, f'Missing native source import {dependency} for {module}')
    # Source evidence from the previous archive remains byte-identical; only
    # this executable packaging recipe is intentionally replaced at its path.
    previous_source_hashes = previous_receipt['packaged_file_sha256']
    previous_unchanged_count = 0
    for name, expected_hash in previous_source_hashes.items():
        require(name in entries, f'Prior source artifact would be dropped: {name}')
        if name != 'delivery_support/package_targeted.py':
            require(digest(entries[name]) == expected_hash,
                    f'Prior evidence or source snapshot changed: {name}')
            previous_unchanged_count += 1
    receipt['preserved_prior_source_artifacts'] = {
        'previous_package_revision': previous_receipt['package_revision'],
        'previous_receipt_sha256': digest(previous_receipt_path),
        'byte_identical_source_artifact_count': previous_unchanged_count,
        'intentionally_updated_source_path': 'delivery_support/package_targeted.py',
        'generated_readme_receipt_and_inventory_files_updated': True,
    }
    receipt['packaged_file_sha256'] = {name: digest(path) for name, path in sorted(entries.items())}
    receipt['packaged_source_file_count'] = len(entries)
    readme = make_readme(records, compile_order, verified_order, diagnostic,
                         promotion_diagnostic, floor_diagnostic, short_diagnostic, veto_diagnostic,
                         fixed_bank_diagnostic)
    verified_list = [dict(module=m, source_sha256=by_module[m]['source_sha256'],
                          group=by_module[m]['group'],
                          public_theorem_count=by_module[m]['public_theorem_count'],
                          receipt=by_module[m]['source_of_record_receipt'],
                          audit_source=by_module[m]['axiom_audit_source'],
                          axiom_log=by_module[m]['axiom_log'],
                          kernel_log=by_module[m]['independent_kernel_replay']['log'])
                     for m in verified_order]
    receipt_path = OUT / 'MUR_Targeted_Flicker_Verification.json'
    bundle = OUT / 'MUR_Targeted_Flicker_Supplement.zip'
    generated = {
        'README.md': readme,
        receipt_path.name: json.dumps(receipt, indent=2) + '\n',
        'MURClosure_Compile_Order.txt': '\n'.join(compile_order) + '\n',
        'MURClosure_Compile_Order.json': json.dumps(source_inventory, indent=2) + '\n',
        'Verified_Modules.txt': '\n'.join(verified_order) + '\n',
        'Verified_Modules.json': json.dumps(verified_list, indent=2) + '\n',
        'reference_only/CubicStrikeGPFPeelAndRungCover_source.json': json.dumps({
            'url': 'https://drive.google.com/file/d/1XZ2FqRh9B5-SuyRfn-cJhi0GiwqZ_tbO/view',
            'sha256': digest(cubic), 'status': 'source_inspected_not_replayed_here'}, indent=2) + '\n',
    }
    require(not set(generated) & set(entries), 'Generated archive entry collision')
    if bundle.is_file():
        with zipfile.ZipFile(bundle) as previous_archive:
            previous_names = set(previous_archive.namelist())
        require(len(previous_names) >= 548, 'The complete revision-6 archive must be retained')
        require(previous_names <= set(generated) | set(entries),
                f'Prior package entries would be dropped: {sorted(previous_names - set(generated) - set(entries))}')
    require(len([name for name in entries if name.startswith('native_kernel/') and name.endswith('.lean')]) == 141,
            'Previously compiled native baseline source inventory changed')
    OUT.mkdir(exist_ok=True)
    temporary_bundle = bundle.with_suffix('.zip.pending')
    temporary_receipt = receipt_path.with_suffix('.json.pending')
    try:
        with zipfile.ZipFile(temporary_bundle, 'w', zipfile.ZIP_DEFLATED) as archive:
            for name in sorted(generated):
                archive.writestr(name, generated[name])
            for name, path in sorted(entries.items()):
                archive.write(path, name)
        with zipfile.ZipFile(temporary_bundle) as archive:
            require(archive.testzip() is None, 'Archive CRC check failed')
            require(len(archive.namelist()) == len(set(archive.namelist())), 'Duplicate archive entry')
            for name, expected_hash in receipt['packaged_file_sha256'].items():
                require(hashlib.sha256(archive.read(name)).hexdigest() == expected_hash,
                        f'Archive bytes differ from validated source: {name}')
        temporary_receipt.write_text(generated[receipt_path.name], encoding='utf-8')
        temporary_bundle.replace(bundle)
        temporary_receipt.replace(receipt_path)
    finally:
        temporary_bundle.unlink(missing_ok=True)
        temporary_receipt.unlink(missing_ok=True)
    print(json.dumps({'bundle': str(bundle), 'bundle_bytes': bundle.stat().st_size,
                      'bundle_sha256': digest(bundle), 'receipt': str(receipt_path),
                      'receipt_bytes': receipt_path.stat().st_size,
                      'receipt_sha256': digest(receipt_path),
                      'prior_supplement_theorems': prior_count,
                      'raster_continuation_theorems': raster_count,
                      'anchored_continuation_theorems': anchored_count,
                      'promotion_continuation_theorems': promotion_count,
                      'short_window_position_continuation_theorems': short_count,
                      'veto_energy_continuation_theorems': veto_count,
                      'source_admission_transport_continuation_theorems': admission_count,
                      'preserved_prior_theorems': preserved_count,
                      'total_audited_theorems': total_count,
                      'audited_module_count': len(records),
                      'murclosure_source_modules': len(modules),
                      'verified_module_order': verified_order,
                      'source_hashes': {r['module']: r['source_sha256'] for r in records}}, indent=2))


if __name__ == '__main__':
    main()
