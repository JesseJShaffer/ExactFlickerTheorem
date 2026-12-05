"""Inspect only the source import closure of the three selected modules."""
from pathlib import Path
from collections import Counter, deque
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
RUNTIME = ROOT.parent / 'reciprocal_work/runtime'
MATHLIB = RUNTIME / 'mathlib4'
CORE = RUNTIME / 'lean-4.36.0-linux/src/lean'
PACKAGES = MATHLIB / '.lake/packages'
TARGETS = [
    'Goldbach.Research.PairedContinuation.GroupedCreditAdmission',
    'Goldbach.Research.PairedContinuation.PureDiscreteFrameRatchetAndRatEnergy',
    'Goldbach.Research.PairedContinuation.GrowingFullWaveKorialObstruction',
]
PREFIXES = ['Mathlib.Analysis', 'Mathlib.Data.Real', 'Mathlib.Data.Complex']
TOKENS = ['omega', 'decide', 'native_decide', 'bv_decide', 'sorry', 'admit',
          'axiom', 'maxRecDepth', 'maxHeartbeats', 'unsafe', 'implemented_by']
TOKEN_RE = re.compile(r'\b(?:' + '|'.join(TOKENS) + r')\b')
IMPORT_RE = re.compile(r'^[ \t]*(?:(?:public|meta)[ \t]+)*import[ \t]+([^\n]+)$')
MODULE_RE = re.compile(r'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*')
QUOTED_NAME_RE = re.compile(r'`{1,2}[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*')
ROOTS = [(ROOT, 'project'), (MATHLIB, 'mathlib')]
ROOTS += [(p, 'package:' + p.name) for p in sorted(PACKAGES.iterdir()) if p.is_dir()]
ROOTS += [(CORE, 'lean'), (CORE / 'lake', 'lean:lake')]


def strip_comments_strings(s):
    out = list(s)
    i, depth, string = 0, 0, False
    while i < len(s):
        if depth:
            if s.startswith('/-', i):
                depth += 1
                out[i:i+2] = [' ', ' ']
                i += 2
            elif s.startswith('-/', i):
                depth -= 1
                out[i:i+2] = [' ', ' ']
                i += 2
            else:
                if s[i] != '\n': out[i] = ' '
                i += 1
        elif string:
            if s[i] == '\\' and i + 1 < len(s):
                if s[i] != '\n': out[i] = ' '
                if s[i+1] != '\n': out[i+1] = ' '
                i += 2
            elif s[i] == '"':
                out[i] = ' '
                string = False
                i += 1
            else:
                if s[i] != '\n': out[i] = ' '
                i += 1
        elif s.startswith('--', i):
            j = s.find('\n', i)
            if j < 0: j = len(s)
            out[i:j] = [' '] * (j-i)
            i = j
        elif s.startswith('/-', i):
            depth = 1
            out[i:i+2] = [' ', ' ']
            i += 2
        elif s[i] == '"':
            string = True
            out[i] = ' '
            i += 1
        else:
            i += 1
    return ''.join(out)


def resolve(name):
    relative = Path(*name.split('.')).with_suffix('.lean')
    for directory, origin in ROOTS:
        candidate = directory / relative
        if candidate.is_file():
            return candidate, origin, str(candidate.relative_to(directory))
    return None


nodes = {}
unresolved = set()


def load_node(name):
    if name in nodes: return nodes[name]
    resolved = resolve(name)
    if resolved is None:
        unresolved.add(name)
        return None
    path, origin, relative = resolved
    data = path.read_bytes()
    raw = data.decode('utf-8')
    clean = strip_comments_strings(raw)
    imports = []
    # Imports belong to the module header. Later metaprogram quotations and
    # interpolated messages containing the word import are not declarations.
    for line in clean.splitlines():
        if not line.strip() or line.strip() in {'module', 'prelude'}:
            continue
        m = IMPORT_RE.fullmatch(line)
        if m is None:
            break
        for token in MODULE_RE.findall(m.group(1)):
            if token not in {'all', 'public', 'meta'} and token not in imports:
                imports.append(token)
    implicit_init = not re.search(r'^\s*prelude\s*$', clean, re.M)
    if implicit_init and name != 'Init' and 'Init' not in imports:
        imports.append('Init')
    raw_hits = Counter(TOKEN_RE.findall(raw))
    code_hits = Counter(TOKEN_RE.findall(clean))
    examples = {}
    raw_lines, code_lines = raw.splitlines(), clean.splitlines()
    for token in raw_hits:
        pattern = re.compile(r'\b' + token + r'\b')
        examples[token] = []
        for i, line in enumerate(raw_lines):
            if pattern.search(line):
                examples[token].append({'line': i + 1, 'text': line.strip()[:240],
                                        'in_code': bool(pattern.search(code_lines[i]))})
                if len(examples[token]) == 2: break
    carrier_examples = []
    quoted_carrier_name_examples = []
    for i, line in enumerate(code_lines):
        without_quoted_names = QUOTED_NAME_RE.sub('', line)
        if 'ℝ' in without_quoted_names or 'ℂ' in without_quoted_names or re.search(r'\b(?:Real|Complex)\b', without_quoted_names):
            carrier_examples.append({'line': i + 1, 'text': raw_lines[i].strip()[:240]})
        elif re.search(r'\b(?:Real|Complex)\b', line):
            quoted_carrier_name_examples.append({'line': i + 1, 'text': raw_lines[i].strip()[:240]})
    carrier_examples = carrier_examples[:3]
    quoted_carrier_name_examples = quoted_carrier_name_examples[:3]
    node = {'module': name, 'origin': origin, 'relative_path': relative,
            'path': path, 'sha256': hashlib.sha256(data).hexdigest(),
            'bytes': len(data), 'lines': len(raw_lines), 'imports': imports,
            'implicit_init': implicit_init, 'raw_hits': raw_hits,
            'code_hits': code_hits, 'examples': examples,
            'carrier_examples': carrier_examples,
            'quoted_carrier_name_examples': quoted_carrier_name_examples,
            'own_source_header': {'module': bool(re.search(r'^module\s*$', raw, re.M)),
                                  'autoImplicit_false': 'set_option autoImplicit false' in raw,
                                  'public_section': '@[expose] public section' in raw}}
    nodes[name] = node
    return node


def walk(root):
    parent = {root: None}
    queue = deque([root])
    while queue:
        current = queue.popleft()
        node = load_node(current)
        if node is None: continue
        for dep in node['imports']:
            if dep not in parent:
                parent[dep] = current
                queue.append(dep)
    return parent


def path_to(parent, target):
    result = []
    while target is not None:
        result.append(target)
        target = parent[target]
    return list(reversed(result))


closures = {target: walk(target) for target in TARGETS}
linarith = walk('Mathlib.Tactic.Linarith')


def summarize(parent):
    reachable = sorted(n for n in parent if n in nodes)
    raw_counts, code_counts = Counter(), Counter()
    for name in reachable:
        raw_counts.update(nodes[name]['raw_hits'])
        code_counts.update(nodes[name]['code_hits'])
    forbidden = [n for n in reachable if any(n == p or n.startswith(p + '.') for p in PREFIXES)]
    carriers = [n for n in reachable if nodes[n]['carrier_examples']]
    return {
        'resolved_modules': len(reachable),
        'origins': dict(Counter(nodes[n]['origin'] for n in reachable)),
        'unresolved_modules': sorted(n for n in parent if n not in nodes),
        'raw_literal_token_counts_including_comments': dict(raw_counts),
        'lexically_filtered_code_token_candidate_counts': dict(code_counts),
        'forbidden_import_prefix_modules': forbidden,
        'first_forbidden_import_paths': {p: path_to(parent, next(n for n in forbidden
            if n == p or n.startswith(p + '.'))) for p in PREFIXES
            if any(n == p or n.startswith(p + '.') for n in forbidden)},
        'real_or_complex_code_reference_module_count': len(carriers),
        'real_or_complex_code_examples': [{'module': n, 'origin': nodes[n]['origin'],
            'path': path_to(parent, n), 'examples': nodes[n]['carrier_examples']}
            for n in carriers[:15]],
        'quoted_module_name_metadata_references': [{'module': n,
            'path': path_to(parent, n), 'examples': nodes[n]['quoted_carrier_name_examples']}
            for n in reachable if nodes[n]['quoted_carrier_name_examples']],
    }


examples_by_origin = {}
for origin in sorted({n['origin'] for n in nodes.values()}):
    table = {}
    for token in TOKENS:
        candidates = [n for n in nodes.values() if n['origin'] == origin and token in n['raw_hits']]
        # Prefer real code occurrences and short import paths for concrete evidence.
        candidates.sort(key=lambda n: (not bool(n['code_hits'].get(token)), len(n['module']), n['module']))
        if candidates:
            table[token] = [{'module': n['module'], 'relative_path': n['relative_path'],
                             'occurrences': n['raw_hits'][token], 'code_occurrences': n['code_hits'].get(token, 0),
                             'examples': n['examples'][token]} for n in candidates[:2]]
    examples_by_origin[origin] = table

own = {}
for target in TARGETS:
    node = nodes[target]
    own[target] = {'sha256': node['sha256'], 'lines': node['lines'],
        'imports': [x for x in node['imports'] if x != 'Init'],
        'raw_literal_hits': dict(node['raw_hits']), 'code_carrier_references': node['carrier_examples'],
        'header': node['own_source_header'],
        'project_modules_in_closure': sorted(n for n in closures[target]
            if n in nodes and nodes[n]['origin'] == 'project'),
        'unchanged_during_audit': hashlib.sha256(node['path'].read_bytes()).hexdigest() == node['sha256']}

report = {
    'scope': 'Read-only source module-header import closure, including public/meta imports and implicit Init; no whole-repository scan.',
    'pinned_lean': (MATHLIB / 'lean-toolchain').read_text().strip(),
    'selected_modules': own,
    'closure_results': {t: summarize(p) for t, p in closures.items()},
    'linarith_closure': summarize(linarith),
    'literal_examples_by_origin': examples_by_origin,
    'union_resolved_module_count': len(nodes),
    'all_unresolved_modules': sorted(unresolved),
    'interpretation': {
        'source_occurrences_are_not_axiom_dependencies': True,
        'raw_literal_counts_are_authoritative_for_the_anywhere_including_comments_contract': True,
        'code_candidate_counts_are_a_lexical_filter_not_a_full_Lean_term_parser': True,
        'quoted_module_names_in_directory_linter_are_metadata_not_imports_or_carriers': True,
        'axiom_token_does_not_by_itself_mean_a_new_custom_axiom': True,
        'own_source_clean_does_not_certify_transitive_cleanliness': True,
        'implicit_init_included': True,
        'meta_imports_included': True,
        'new_sources_modified': False,
        'compiled_or_rebuilt': False,
    },
}
out = ROOT / 'Verification/DiscreteTransitiveImportAudit.json'
out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n')
assert out.stat().st_size < 2_000_000
manifest = [{'module': n['module'], 'origin': n['origin'], 'relative_path': n['relative_path'],
             'sha256': n['sha256'], 'bytes': n['bytes']} for n in sorted(nodes.values(), key=lambda n: n['module'])]
mp = ROOT / 'Verification/DiscreteTransitiveImportManifest.json'
mp.write_text(json.dumps(manifest, ensure_ascii=False, separators=(',', ':')) + '\n')
assert mp.stat().st_size < 2_000_000
print(json.dumps({'audit': str(out), 'audit_bytes': out.stat().st_size,
    'audit_sha256': hashlib.sha256(out.read_bytes()).hexdigest(),
    'manifest': str(mp), 'manifest_bytes': mp.stat().st_size,
    'manifest_sha256': hashlib.sha256(mp.read_bytes()).hexdigest(),
    'resolved_modules': len(nodes), 'unresolved': sorted(unresolved),
    'own_source_changes': [t for t in TARGETS if not own[t]['unchanged_during_audit']],
    'summary': {t: {'modules': report['closure_results'][t]['resolved_modules'],
        'forbidden_prefix_modules': len(report['closure_results'][t]['forbidden_import_prefix_modules']),
        'carrier_code_modules': report['closure_results'][t]['real_or_complex_code_reference_module_count']}
        for t in TARGETS}}, ensure_ascii=False), flush=True)
