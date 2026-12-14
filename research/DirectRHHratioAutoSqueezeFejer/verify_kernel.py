"""Run from the sealed room. Build only private copies, recheck, then compare the replay."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
EFT = HERE.parents[1]
LIB = Path(os.getenv("EFT_LAKE", Path.home()/"VirtualFiles/Lake/NewMagik"))
SHELF = EFT.parent/"EFT_Precomputed_Space/theorem_crystal"
SOURCE = HERE.parent/"v3_46A_DirectRH_NonCircular_Saddle_Survey2_Lab"/"receipt_v3_46A.json"
SOURCE_SHA = "24a2e80d557d56ee5bde7ddaf8ba94178da7fdda28fae2c6abebb9f519596826"
MODULES = ("DirectRHGeneralizedNonCircularReceiver",
           "DirectRHPacketGeometryAndSmoothstepTapers",
           "Gem04HorizonSawtoothAndFejerB1OptimalDipole")
NS = "ExactFlickerTheorem.Research.DirectRHHratioAutoSqueezeFejer."
BAN = re.compile(r"sorry|admit|omega|decide|grind|lia|axiom|maxRecDepth|maxHeartbeats|override|unsafe|extern\b")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BASE = HERE/".work"/".lake"
ENV = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0-rc1",
           PYTHONDONTWRITEBYTECODE="1", LEAN_NUM_THREADS="5", TMPDIR=str(BASE))
ENV.pop("LEAN_PATH",None)


def run(args, work=HERE, env=ENV, src=None):
    r = subprocess.run(args, cwd=work, env=env, input=src, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode:
        raise RuntimeError(r.stdout[:750]+r.stdout[750:][-3500:])
    return r.stdout


def digest(p):
    with p.open("rb") as f:
        h=sha256()
        for chunk in iter(lambda:f.read(1048576), b""):
            h.update(chunk)
        return h.hexdigest()


def custody(final=False):
    hashes="".join(f"{digest(p)}  {p.name}\n" for p in sorted(SHELF.glob("*_ro.sqlite")))
    assert len(hashes.splitlines())==6 and hashes==(HERE/"crystal_masters.sha256").read_text()
    assert digest(SOURCE)==SOURCE_SHA
    if final:
        (HERE/"crystal_final.sha256").write_text(hashes)


def verify(work):
    env = dict(ENV, TMPDIR=str(work))
    dest=work/".lake/build/lib/lean"
    dest.mkdir(parents=True)
    for root in [LIB/"build/lib/lean",*sorted((LIB/"packages").glob("*/.lake/build/lib/lean"))]:
        for src in root.iterdir():
            assert src.name.split(".")[0] not in MODULES
            link=dest/src.name
            if not link.exists() and not link.is_symlink():
                link.symlink_to(src)
    roots=", ".join(chr(96)+m for m in MODULES)
    (work/"lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage v346b\n"
        "lean_lib HratioProof where\n  roots := #["+roots+"]\n")
    names, kinds, edges = [],Counter(),{}
    for m in MODULES:
        p=HERE/(m+".lean")
        src=p.read_text()
        assert len(src.splitlines())<350 and not BAN.search(src),m
        assert re.findall(r"(?m)^set_option.*$",src)==["set_option autoImplicit false"]
        edges[m]=re.findall(r"(?m)^public import ([\w.]+)$",src)
        for k,n in re.findall(r"(?m)^(theorem|lemma|def|abbrev|structure|inductive)\s+([\w.]+)",src):
            names.append(NS+n)
            kinds[k]+=1
        shutil.copyfile(p,work/p.name)
    assert len(set(names))==len(names)
    log=[run(["lean","--version"],work,env).strip(),
         f"Source inspection PASS. {len(names)} declarations {dict(kinds)}. Zero forbidden tokens."]
    build=run(["lake","build","HratioProof","--wfail"],work,env)
    log.append("Private lake build HratioProof --wfail PASS. "+build.strip().splitlines()[-1])
    print(log[-1],flush=True)
    env["LEAN_PATH"]=str(dest)

    def check(m):
        p=work/(m+".lean")
        f=dest/(m+".olean")
        assert f.is_file() and not f.is_symlink() and digest(p)==digest(HERE/p.name)
        run(["lean","-DwarningAsError=true",p.name],work,env)
        run(["leanchecker",m],work,env)
        print(m,"leanchecker PASS",flush=True)
        return (f"{m} {len(p.read_text().splitlines())} lines -DwarningAsError=true + leanchecker PASS\n"
                f"  source {digest(p)}\n  olean {f.stat().st_size} bytes {digest(f)}")
    with ThreadPoolExecutor(max_workers=2) as pool:
        log.extend(pool.map(check,MODULES))
    stdin=["lean","-DwarningAsError=true","--stdin"]
    imports="".join(f"import {m}\n" for m in MODULES)
    checks=imports+"".join("#check "+n+"\n" for n in names)
    checks+="".join("#print "+NS+n+"\n" for n in ("FactoredBudget","FiniteRatioBudget","ratioError"))
    signatures=run(stdin,work,env,checks)
    assert "direct_rh_v346b_capstone" in signatures
    (HERE/"compiled_signatures.txt").write_text(signatures)
    ax=run(stdin,work,env,imports+"".join("#print axioms "+n+"\n" for n in names))
    facts=re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)",ax)
    assert len(facts)==len(names) and {n for n,_ in facts}==set(names),ax[:500]
    assert all(set(re.findall(r"[\w.]+",a))<=ALLOWED for _,a in facts)
    # Check direct proof-term links independently of the Crystal text index.
    probe=imports+"""open Lean
run_elab do
  let env ← getEnv
  let mods : List Name := [MODULES]
  for (nm,info) in env.constants.toList do
    let some i := env.getModuleIdxFor? nm | continue
    let a := env.header.moduleNames[i.toNat]!
    unless mods.contains a do continue
    for v in info.getUsedConstantsAsSet do
      let some j := env.getModuleIdxFor? v | continue
      let b := env.header.moduleNames[j.toNat]!
      if a != b then logInfo m!"EDGE {a} {b} {v}"
""".replace("MODULES",roots)
    actual=run(stdin,work,env,probe)
    used={}
    for m,imp,v in re.findall(r"EDGE (\S+) (\S+) (\S+)",actual):
        used.setdefault((m,imp),set()).add(v)
    for m in MODULES:
        missing=[imp for imp in edges[m] if (m,imp) not in used]
        assert not missing,(m,missing)
        for imp in edges[m]:
            log.append(f"  {m} -> {imp} via {min(used[m,imp])}")
    log.append(f"Lean environment PASS {sum(map(len,edges.values()))} direct imports used")
    log+=[f"All {len(facts)} public axioms checks PASS under {sorted(ALLOWED)}", ax.strip()]
    print(log[-2],flush=True)
    return log


def reject_noninteger(value):
    raise ValueError(value)


def compare(data):
    a=json.loads(data,parse_float=reject_noninteger,parse_constant=reject_noninteger)
    assert a['all_checks_ok']
    src=json.loads(SOURCE.read_bytes())
    rows=src['track3_zeta_free_cuts_and_gem04']
    baseline=rows['zeta_free_selector_comparison_c1_a0p5']['w9__ring_148']
    summary=a['summary']
    for name, label in [('sharp','sh'), ('ratio','rt')]:
        assert summary['one_then_twice_passes'][name]==[
            baseline[label+'_B1_Mnc_pass'],baseline[label+'_B1_Mnc_2x_pass']]
        assert summary['cuts_ruled_out_by_twice_error'][name]==36-baseline[label+'_B1_Mnc_2x_pass']
    for q,lab in (('quarter','q0_Qdiv4'),('900','q0_900')):
        measured=summary['gem04'][q]
        expected=rows['gem04_and_peel23_paired_ablation_c1_a0p5'][lab]
        for key, key2 in [('fixed','EFT_OFF_gem04_W900_coh_passes'),
                          ('horizon','EFT_ON_gem04_X0_coh_passes'),
                          ('coherent','EFT_ON_exact_M_abs_passes')]:
            assert measured[key]==expected[key2]
        for key,key2 in [('fixed_peak_saw','max_sawcap_W900'), ('horizon_peak_saw','max_sawcap_X0')]:
            assert abs(F(*measured[key])-F(*expected[key2]))<F(1,1000000)
    reference=src['track4_fejer_B1_weil_dipole']['by_primorial']
    n=0
    for height, levels in a['dipoles'].items():
        for H, record in levels.items():
            for col,key in [('3','optimal_L3'),('20','narrow_L20')]:
                expected=reference['H_'+H][height]['Fejer_B1_'+key]
                for x,y in [('delta_crit','delta'), ('Pole','pole'), ('W_online','online'),
                            ('P_H','P_H'), ('W_arch','arch'),('EFT_OFF_no_PH_W_online','omitting_PH')]:
                    err=abs(F(*expected[x])-F(*record[col][y]))
                    assert err < F(1,10000000000 if x=='delta_crit' else 100000000),(err,x,height,H)
                    n+=1
    assert n==192
    return [f"Post-replay comparison PASS against survey {SOURCE_SHA}",
            "All 4 selector counts and 6 fixed-cut counts agree. All four peak saw caps agree within 1e-6.",
            "32 dipole crossings / clipped outputs within 1e-10. 160 pole / arch / prime / online readings within 1e-8."]


def replays():
    replay=HERE/'replay.py'
    prior=digest(replay)
    first=subprocess.check_output([sys.executable,'-B',replay],cwd=HERE,env=ENV)
    second=subprocess.check_output([sys.executable,'-B',replay],cwd=HERE,env=ENV)
    assert first==second and prior==digest(replay)
    (HERE/'receipt_v346b.json').write_bytes(first)
    return first,second


def seal(log, first, second):
    assert first==second==(HERE/'receipt_v346b.json').read_bytes()
    log.extend([f"Fresh replays 2/2 byte-identical {len(first)} bytes {sha256(first).hexdigest()}",
                "Zero JSON floating point numbers."]+compare(first))
    run([sys.executable,'-B',HERE/'audit_crystal.py'])
    log.append("Private Crystal PASS 4/4 roadmap names, 3/3 grounded, 0 unused, 0 tombstones.")
    audit=json.loads(run([sys.executable,'-B',EFT/'Tracking/Build_Audits/audit_nff_research_lab.py',
                           '.','--mode','eft','--json','--require-receipt']))
    assert audit['passed'] and audit['violation_count']==0, audit
    (HERE/'eft_audit.txt').write_text(json.dumps(audit,indent=2,sort_keys=True)+'\n')
    log.append("EFT receipt and Python audit PASS. Zero violations.")
    custody(True)
    log.append("Six frozen Crystal digests match before and after. Survey digest unchanged.")
    log.extend(f"{p.name} {digest(p)}" for p in sorted(HERE.glob('*.py')))
    (HERE/'kernel_audit.txt').write_text('\n'.join(log)+'\n')
    print('All checks passed.',sha256(first).hexdigest())


def main():
    assert __debug__ and {p.stem for p in HERE.glob('*.lean')}==set(MODULES)
    BASE.mkdir(parents=True,exist_ok=True)
    custody()
    with TemporaryDirectory(dir=BASE) as work, ThreadPoolExecutor(max_workers=1) as pool:
        receipt=pool.submit(replays)
        log=verify(Path(work))
        first,second=receipt.result()
    seal(log,first,second)


if __name__=='__main__':
    main()
