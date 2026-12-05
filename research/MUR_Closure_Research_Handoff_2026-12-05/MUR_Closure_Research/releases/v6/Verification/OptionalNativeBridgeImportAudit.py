"""Read-only dependency audit of the optional concrete native bridge."""
from pathlib import Path
import hashlib
import json
from collections import Counter

HERE = Path(__file__).resolve().parent
original_audit = HERE / 'DiscreteTransitiveImportAudit.json'
original_manifest = HERE / 'DiscreteTransitiveImportManifest.json'
preserved = {str(p): hashlib.sha256(p.read_bytes()).hexdigest()
             for p in [original_audit, original_manifest]}
support = (HERE / 'DiscreteTransitiveImportAudit.py').read_text()
# Load only constants and reusable reader functions, never its output-writing body.
exec(compile(support[:support.index('closures =')], str(HERE / 'DiscreteTransitiveImportAudit.py'), 'exec'))
exec(compile(support[support.index('def summarize'):support.index('examples_by_origin =')],
             str(HERE / 'DiscreteTransitiveImportAudit.py'), 'exec'))
NATIVE = ROOT.parent / 'reciprocal_work/native_kernel'
BRIDGE_ROOT = ROOT.parent / 'native_integration_audit'
ROOTS.insert(1, (NATIVE, 'cached_native_project'))
ROOTS.insert(1, (BRIDGE_ROOT, 'optional_native_audit'))
target = 'ConcreteCarrierBridgeAudit'
parents = walk(target)
summary = summarize(parents)
native = sorted((n for n in nodes.values() if n['origin'] == 'cached_native_project'),
                key=lambda n: n['module'])
native_raw, native_code = Counter(), Counter()
native_evidence = []
for n in native:
    native_raw.update(n['raw_hits'])
    native_code.update(n['code_hits'])
    if n['raw_hits']:
        native_evidence.append({'module': n['module'], 'relative_path': n['relative_path'],
            'raw_literal_counts': dict(n['raw_hits']),
            'lexically_filtered_code_candidate_counts': dict(n['code_hits']),
            'examples': n['examples']})

fresh_manifest = ROOT.parent / 'v6_current_sources/NativeBridgeCurrentSourceMatches.json'
fresh = json.loads(fresh_manifest.read_text())
for item in fresh:
    cached_path = NATIVE / item['relative_path']
    current_path = ROOT.parent / 'v6_current_sources' / item['relative_path']
    item['cached_hash_rechecked'] = hashlib.sha256(cached_path.read_bytes()).hexdigest()
    item['current_hash_rechecked'] = hashlib.sha256(current_path.read_bytes()).hexdigest()
    item['both_hashes_match_record'] = item['cached_hash_rechecked'] == item['current_hash_rechecked'] == item['sha256']
    assert item['both_hashes_match_record']
    name = item['relative_path'].removesuffix('.lean').replace('/', '.')
    item['in_optional_bridge_closure'] = name in parents

original = json.loads(original_audit.read_text())
own = {}
for name in TARGETS:
    n = nodes[name]
    expected = original['selected_modules'][name]['sha256']
    actual = hashlib.sha256(n['path'].read_bytes()).hexdigest()
    own[name] = {'expected_sha256': expected, 'actual_sha256': actual,
                 'unchanged': expected == actual, 'raw_prohibited_hits': dict(n['raw_hits'])}
    assert own[name]['unchanged']
bridge = nodes[target]
carrier_review = []
unclassified_carrier_candidates = []
for candidate in summary['real_or_complex_code_examples']:
    node = nodes[candidate['module']]
    lines = node['path'].read_text().splitlines()
    for example in candidate['examples']:
        if (candidate['module'] == 'Mathlib.Algebra.Star.Basic'
                and example['text'] == 'alias Complex.conj_conj := starRingEnd_self_apply'
                and 'variable [CommSemiring R] [StarRing R]' in lines
                and 'theorem starRingEnd_self_apply (x : R) : starRingEnd R (starRingEnd R x) = x := star_star x' in lines):
            selected = ['variable [CommSemiring R] [StarRing R]',
                'theorem starRingEnd_self_apply (x : R) : starRingEnd R (starRingEnd R x) = x := star_star x',
                example['text']]
            carrier_review.append({
                'module': candidate['module'], 'source_sha256': node['sha256'],
                'lexical_candidate_retained': example,
                'classification': 'Namespace alias of a generic theorem, not an instance of the complex carrier.',
                'reason': 'The aliased statement is universally parameterized by a commutative star semiring R; no real or complex type is introduced or instantiated.',
                'source_evidence': [{'line': i + 1, 'text': text}
                    for i, text in enumerate(lines) if text in selected],
                'actual_real_or_complex_carrier': False,
            })
        else:
            unclassified_carrier_candidates.append({'module': candidate['module'], 'example': example})
report = {
    'target': target,
    'scope': 'Optional native integration harness, separate from the three standalone module closures.',
    'bridge_source_sha256': bridge['sha256'],
    'bridge_source_lines': bridge['lines'],
    'bridge_raw_prohibited_hits': dict(bridge['raw_hits']),
    'closure': summary,
    'carrier_candidate_semantic_review': carrier_review,
    'unclassified_carrier_candidates': unclassified_carrier_candidates,
    'cached_native_source_count': len(native),
    'cached_native_raw_literal_counts_including_comments': dict(native_raw),
    'cached_native_lexically_filtered_code_candidate_counts': dict(native_code),
    'cached_native_literal_evidence': native_evidence,
    'cached_native_sources': [{'module': n['module'], 'relative_path': n['relative_path'],
                               'sha256': n['sha256'], 'bytes': n['bytes']} for n in native],
    'four_current_native_source_matches': fresh,
    'entire_native_closure_freshly_downloaded': False,
    'fresh_comparison_scope': 'Only the four listed native declarations were refreshed and checked against cached sources; remaining native dependencies are from the retained baseline.',
    'standalone_sources': own,
    'original_standalone_audit_outputs_unchanged': all(
        hashlib.sha256(Path(p).read_bytes()).hexdigest() == h for p, h in preserved.items()),
    'no_source_mutations': True,
    'compile_or_kernel_replay_performed_by_this_audit': False,
    'interpretation': {
        'raw_source_hits_are_not_theorem_axiom_dependencies': True,
        'optional_native_evidence_does_not_extend_the_standalone_dependency_contract': True,
        'literal_transitive_toolchain_zero_token_contract_satisfied': not summary['raw_literal_token_counts_including_comments'],
        'analysis_real_complex_module_imports_present': bool(summary['forbidden_import_prefix_modules']),
        'mathematical_real_complex_code_reference_candidates_present': bool(summary['real_or_complex_code_reference_module_count']),
        'all_recorded_carrier_candidates_reviewed': not unclassified_carrier_candidates,
        'actual_real_or_complex_carrier_observed': any(
            item['actual_real_or_complex_carrier'] for item in carrier_review),
        'carrier_review_is_source_inspection_not_a_formal_type_dependency_proof': True,
    },
}
assert report['original_standalone_audit_outputs_unchanged']
out = HERE / 'OptionalNativeBridgeImportAudit.json'
out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n')
assert out.stat().st_size < 2_000_000
print(json.dumps({'output': str(out), 'bytes': out.stat().st_size,
    'sha256': hashlib.sha256(out.read_bytes()).hexdigest(),
    'modules': summary['resolved_modules'], 'unresolved': summary['unresolved_modules'],
    'forbidden_prefix_modules': len(summary['forbidden_import_prefix_modules']),
    'carrier_code_modules': summary['real_or_complex_code_reference_module_count'],
    'cached_native_sources': len(native), 'cached_native_raw_tokens': dict(native_raw),
    'cached_native_code_candidates': dict(native_code),
    'standalone_outputs_unchanged': report['original_standalone_audit_outputs_unchanged']}, ensure_ascii=False), flush=True)
