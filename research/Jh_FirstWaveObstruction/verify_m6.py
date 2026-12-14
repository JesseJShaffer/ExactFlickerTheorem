"""Private package, deterministic paired replay, read-only source and local Crystal checks."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import shutil
import sqlite3
import sys

from verify_checkpoint import (ALLOWED, BANNED, DECL, HERE, LIB, NS, ROOT, TARGETS,
                               TOOLCHAIN, command, digest)

DAG=ROOT.parent/'CrystalCaverns/TheoremCrystal/eft_dag.py'
CURVES=HERE.parent/'FLogPLogGLogCurves'
RULERS='RulerCuts RulerSandwich RationalPatch RungContinuity CurveConcavity CurvePincer ReciprocalRungs StageRulers HeadScales'.split()
NEW=sorted(p.stem for p in HERE.glob('JhM6*.lean'))
JH=TARGETS+NEW
PY=[sys.executable,'-B']


def kernel_controls(work,env):
    data=json.loads((HERE/'receipt_m6.json').read_text())
    code=['import JhM6Relay','open '+NS]
    expected=[]
    for row in data['results']:
        g=row['groups']['fresh_gap']
        if row['W']>2310:
            continue
        table=g['by_y']
        y=g['y_min']
        prev=max(int(i) for i in table if int(i)<y)
        for a in (y,prev):
            stat=table[str(a)]
            args=' '.join(map(str,[row['W'],stat['t'],row['h'],row['q'],row['z']]))
            code.append(f'#eval [headSupply {args},headBill {args} {a},splitBill {args} {a},wideSpill {args} {a}]')
            t=stat['tight']
            supply=t['S']+t['X']
            debit=t['H']+t['B']+t['spill']
            expected.append([supply,debit,debit-t['nearSpill'],t['spill']-t['nearSpill']])
    result=command(['lean','-DwarningAsError=true','--stdin'],work,env,'\n'.join(code)+'\n')
    assert list(map(json.loads,result.splitlines()))==expected
    return [f'Lean and Python matched at {len(expected)} tight winning and preceding heads',result]


def check_proofs(work,env):
    dest=work/'.lake/build/lib/lean'
    dest.mkdir(parents=True)
    mods=RULERS+JH
    for source in [LIB/'build/lib/lean',*sorted((LIB/'packages').glob('*/.lake/build/lib/lean'))]:
        for p in source.iterdir():
            assert p.stem not in mods
            link=dest/p.name
            if not link.is_symlink() and not link.exists():
                link.symlink_to(p)
    roots=', '.join(chr(96)+m for m in mods)
    (work/'lakefile.lean').write_text('import Lake\nopen Lake DSL\npackage jhsealed\n'
                                      'lean_lib M6Checkpoint where\n  roots := #['+roots+']\n')
    decls=[]
    summary=Counter()
    for m in mods:
        path=(CURVES if m in RULERS else HERE)/(m+'.lean')
        src=path.read_text()
        if m in NEW:
            assert len(src.splitlines())<220 and not BANNED.search(src)
            assert not re.search(r'ℝ|ℂ|\b(Real|Complex|noncomputable|partial|opaque|extern)\b',src)
            assert re.findall(r'(?m)^set_option.*$',src)==['set_option autoImplicit false']
        namespace='ExactFlickerTheorem.Research.FLogPLogGLogCurves' if m in RULERS else NS
        for kind,name in DECL.findall(src):
            decls.append(namespace+'.'+name)
            if m in NEW:
                summary[kind]+=1
        shutil.copyfile(path,work/path.name)
    log=[command(['lean','--version'],work,env),str(dict(summary))]
    print(command(['lake','build','M6Checkpoint','--wfail'],work,env)[-200:],flush=True)
    log.append('Private package --wfail PASS')
    env['LEAN_PATH']=str(dest)
    def replay(m):
        command(['leanchecker',m],work,env)
        source=work/(m+'.lean')
        artifact=dest/(m+'.olean')
        assert not artifact.is_symlink()
        print(m,'leanchecker PASS',flush=True)
        return f'{m}  {len(source.read_text().splitlines())} lines  leanchecker PASS\n  source {digest(source)}\n  olean {artifact.stat().st_size} bytes  {digest(artifact)}'
    with ThreadPoolExecutor(max_workers=3) as pool:
        log.extend(pool.map(replay,mods))
    code=''.join(f'import {m}\n' for m in mods)+"""
open Lean
run_elab do
  for nm in [`Real, `Complex, `Real.log] do
    if (← getEnv).contains nm then throwError m!"unexpected dependency {nm}"
"""
    result=command(['lean','-DwarningAsError=true','--stdin'],work,env,
                   code+''.join('#print axioms '+n+'\n' for n in decls))
    facts=re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)",result)
    assert len(facts)==len(decls) and set(decls)=={n for n,_ in facts},result
    assert all(set(re.findall(r'[\w.]+',deps))<=ALLOWED for _,deps in facts)
    log+=['Environment excludes Real, Complex, Real.log',
          f'{len(facts)} named declarations audited. Allowed foundations {sorted(ALLOWED)}',result]
    log.append(command([*PY,'m6_anchor.py'],HERE,env))
    log.extend(kernel_controls(work,env))
    (HERE/'verification_M6.txt').write_text('\n'.join(log)+'\n')


def check_crystal(work,env):
    db=work/'local.sqlite'
    command([*PY,DAG.with_name('build_crystal.py'),'--preset','eft','--no-ro','--db',db,
             '--portable',work/'local.json.gz'],work,env)
    def query(args):
        return json.loads(command([*PY,DAG,'--db',db,'--json',*args],work,env))
    summary=query(['drift-check','jh_active'])
    print(summary,flush=True)
    assert summary['modules']==len(JH)
    assert not any(summary[k] for k in ('tombstoned_modules','tombstone_0xff_hits','forbidden_tokens',
                                         'rc_quarantined_modules','modules_with_zero_key_pillars'))
    log=[json.dumps(summary,indent=2)]
    with sqlite3.connect(db.as_uri()+'?mode=ro&immutable=1',uri=True) as conn:
        hashes=dict(conn.execute("SELECT import_path,sha256 FROM lean_modules WHERE corpus='jh_active'"))
    for m in JH:
        assert hashes[m]==digest(HERE/(m+'.lean'))
        cut=query(['cutset',m,'--corpus','jh_active'])
        unused=cut['unused_direct_imports']
        if m in NEW:
            assert not unused,(m,unused)
        else:
            # The sealed entry points are outside the writable research scope.
            baseline=json.loads(command([*PY,DAG,'--shelf','eft','--json','cutset',m,
                                         '--corpus','jh_active'],work,env))
            assert sorted(baseline['unused_direct_imports'])==sorted(unused),(m,unused)
        log.append(f'{m}  hash matched {hashes[m]}  unused direct imports {len(unused)}')
        if unused:
            log.append('  pre-existing in the sealed master '+json.dumps(unused))
    (HERE/'crystal_M6.txt').write_text('\n'.join(log)+'\n')


def check_replay(work,env):
    files=[]
    for i in (1,2):
        raw=work/f'run{i}'
        command([*PY,HERE/'m6_run.py',raw]+(['retile'] if i==2 else []),work,env)
        path=work/f'run{i}.json'
        command([*PY,HERE/'probe_m6.py',raw,path],work,env)
        files.append(path)
    assert files[0].read_bytes()==files[1].read_bytes()
    shutil.copyfile(files[0],HERE/'receipt_m6.json')
    print('Identical replays',digest(files[0]),flush=True)


def main():
    assert __debug__ and set(JH)=={p.stem for p in HERE.glob('*.lean')}
    env=dict(os.environ,ELAN_TOOLCHAIN=TOOLCHAIN,PYTHONDONTWRITEBYTECODE='1')
    env.pop('LEAN_PATH',None)
    base=HERE/'.m6/.lake'
    base.mkdir(parents=True,exist_ok=True)
    for mode,action in [('replay',check_replay),('proofs',check_proofs),('crystal',check_crystal)]:
        if len(sys.argv)>1 and mode not in sys.argv[1:]:
            continue
        with TemporaryDirectory(dir=base) as d:
            action(Path(d),dict(env,TMPDIR=d))
    command(['sha256sum','-c','M6_readonly.sha256'],HERE,env)
    result=json.loads(command([*PY,ROOT/'Tracking/Build_Audits/audit_nff_research_lab.py','.',
                               '--mode','eft','--require-receipt','--json'],HERE,env))
    assert result['passed'] and not result['violation_count']
    print('Unchanged sealed inputs. EFT audit PASS',len(result['python_files_audited']),
          'Python files',len(result['receipts_audited']),'receipts',flush=True)


if __name__=='__main__':
    main()
