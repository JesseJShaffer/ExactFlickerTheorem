"""Inspect W4 public sources and optionally certify two builds in a pinned local project.

    python -B lean_check.py
    python -B lean_check.py --lean-project /path/to/project --receipt /tmp/v25-lean.json

Imported module names come from fresh kernel environments loading actual .olean files.
The temporary import reader itself is excluded from each blueprint's dependency set.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
IMPORTS = {
    'PoleKilledWeilRayleighCertificate': (
        'Mathlib.Algebra.BigOperators.Ring.Finset', 'Mathlib.Algebra.Order.BigOperators.Group.Finset',
        'Mathlib.Algebra.Order.Ring.Abs', 'Mathlib.Algebra.Order.Ring.Rat', 'Mathlib.Data.Fintype.Basic'),
    'WaveSegmentDiscrepancyToPrimeFloor': (
        'Mathlib.Algebra.Order.Ring.Rat', 'Mathlib.Data.Finset.Card',
        'Mathlib.Data.Nat.Prime.Basic', 'Mathlib.Tactic.Linarith.Frontend')}
THEOREMS = {
    'PoleKilledWeilRayleighCertificate': ('quadForm_add','rayleigh_coercivity','block_price',
        'lcmAnchor_block_invariance','quadForm_scaled','cone_mix_price'),
    'WaveSegmentDiscrepancyToPrimeFloor': ('physical_budget','discrepancy_to_prime_floor')}
SPACE = 'ExactFlickerTheorem.RiemannHypothesis.Research'
BAD_SOURCE=re.compile(r'\b(?:sorry|sorryAx|admit|omega|lia|(?:native_|bv_)?decide|grind|axiom|unsafe|maxRecDepth|maxHeartbeats)\b|QuadraticReciprocity|GaussSum|Real|Complex|ℝ|ℂ')

def audit_root(root=None):
    return HERE if root is None else Path(root).resolve()

def scan(root=None):
    folder=audit_root(root)/'blueprints'
    if {f.stem for f in folder.glob('*.lean')}!=set(IMPORTS):
        raise ValueError('Expected exactly the two named W4 files')
    counts={}
    for stem,roots in IMPORTS.items():
        s=(folder/(stem+'.lean')).read_text()
        names=re.findall(r'^public import ([\w.]+)$',s,re.M)
        if tuple(names)!=roots or len(names)!=len(re.findall(r'^\s*(?:public\s+|private\s+|meta\s+)*import\b',s,re.M)):
            raise ValueError(f'{stem} has extra or unmatched imports')
        if not s.startswith('module\n') or BAD_SOURCE.search(s) or len(s.splitlines())>=160:
            raise ValueError(f'{stem} failed format/token bounds')
        for wanted in ('set_option autoImplicit false','@[expose] public section',f'namespace {SPACE}.{stem}',*('theorem '+t+' ' for t in THEOREMS[stem])):
            if wanted not in s:raise ValueError(f'Missing {wanted!r} in {stem}')
        counts[stem]=len(s.splitlines())
    return {'blueprint_line_counts': counts, 'forbidden_source_tokens': 0,
            'direct_imports_match_allowlist': True,
            'pinned_kernel_and_transitive_imports': 'requires --lean-project'}

READER='''import Lean

open Lean

def main (args : List String) : IO Unit := do
  match args with
  | [dir, mod] =>
    initSearchPath (← findSysroot) [System.FilePath.mk dir]
    let env ← importModules #[{module := mod.toName}] {}
    for n in env.allImportedModuleNames do
      IO.println ("MODULE " ++ n.toString)
    IO.println ("TYPE Real " ++ toString (env.contains `Real))
    IO.println ("TYPE Complex " ++ toString (env.contains `Complex))
  | _ => throw (IO.userError "expected directory and module")
'''

def check_dependency(name):
    parts=name.split('.')
    return (any(x in {'QuadraticReciprocity','GaussSum','Analysis','Real','Complex','EReal','NNReal','ENNReal'} or
                x.startswith(('RealNumbers','ComplexExtensionTopology')) for x in parts)
            or bool(set(parts)&{'Goldbach','RiemannHypothesis','FiberSpace','ES_Zeros','FiveUP','LegendreClosure','Operations'}))

def parse_types_and_dependencies(output,stem,direct):
    modules=sorted({line[7:] for line in output.splitlines() if line.startswith('MODULE ')})
    if stem not in modules or not set(direct).issubset(modules):
        raise ValueError(f'Incomplete .olean environment for {stem}')
    types={p[1]:p[2] for line in output.splitlines() if (p:=line.split())[:1]==['TYPE'] and len(p)==3}
    if types!={'Real':'false','Complex':'false'}:
        raise ValueError(f'{stem} analytic type audit: {types}')
    bad=[name for name in modules if name != stem and check_dependency(name)]
    if bad:raise ValueError(f'{stem} has {len(bad)} forbidden transitive imports: '+', '.join(bad))
    return modules

def parse_axioms(output,names):
    deps={}
    for name in names:
        pat=r"'"+re.escape(name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        m=re.search(pat,output)
        if not m:raise ValueError(f'No compiler dependency receipt for {name}: '+output)
        axioms=[] if not m[1] else [s.strip() for s in m[1].split(',') if s.strip()]
        if set(axioms)-{'propext','Classical.choice','Quot.sound'}:
            raise ValueError(f'Unapproved logical dependency for {name}: {axioms}')
        deps[name]=axioms
    return deps

def build(project,root=None):
    package=audit_root(root);static=scan(package)
    project=Path(project).resolve()
    lake=shutil.which('lake')
    if lake is None:raise RuntimeError('Pinned local Lake/Lean toolchain is unavailable')
    if not project.is_dir():raise ValueError(f'Lean project not found: {project}')
    commands=[lake,'env','lean']
    def invoke(args):
        proc=subprocess.run(commands+args,cwd=project,stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT,text=True)
        if proc.returncode:raise RuntimeError(proc.stdout)
        return proc.stdout
    version=invoke(['--version']).strip()
    if not re.search(r'\bversion 4\.36\.0(?:,|\s|\))',version):
        raise ValueError(f'Expected final Lean 4.36.0, found {version}')
    static['pinned_kernel_and_transitive_imports']='checked in project supplied to --lean-project'
    result={'lean_version':version,'static_checks':static,'modules':{}}
    with TemporaryDirectory() as tmp:
        temp=Path(tmp)
        reader=temp/'AuditReader.lean';reader.write_text(READER)
        for stem,direct in IMPORTS.items():
            original=(package/'blueprints'/(stem+'.lean')).read_bytes()
            module='RiemannHypothesis.Research.'+stem
            base=temp/'RiemannHypothesis'/'Research';base.mkdir(parents=True,exist_ok=True)
            source=base/(stem+'.lean');source.write_bytes(original)
            obj=base/(stem+'.olean')
            invoke(['--root='+tmp,'-DwarningAsError=true','-o',str(obj),str(source)])
            names=[f'{SPACE}.{stem}.{t}' for t in THEOREMS[stem]]
            # Run the identical development with read-only diagnostic commands appended.
            source.write_bytes(original+b'\n'+''.join('#print axioms '+name+'\n' for name in names).encode())
            axioms=parse_axioms(invoke(['--root='+tmp,'-DwarningAsError=true',str(source)]),names)
            modules=parse_types_and_dependencies(invoke(['--root='+tmp,'--run',str(reader),tmp,module]),module,direct)
            result['modules'][stem]={'source_sha256':sha256(original).hexdigest(),'olean_sha256':sha256(obj.read_bytes()).hexdigest(),
               'transitive_module_count_including_self':len(modules),'transitive_modules_including_self':modules,
               'Real_decl_present':False,'Complex_decl_present':False,'theorem_axioms':axioms}
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--lean-project',type=Path);p.add_argument('--receipt',type=Path)
    a=p.parse_args()
    data=build(a.lean_project) if a.lean_project else scan()
    encoded=json.dumps(data,sort_keys=True,indent=2)+'\n'
    if a.receipt:a.receipt.write_text(encoded)
    else:print(encoded,end='')
if __name__=='__main__':main()
