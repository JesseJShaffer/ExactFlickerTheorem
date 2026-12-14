"""Rebuild the discrete closure and check proof terms, declarations and custody."""
import sys
sys.dont_write_bytecode = True
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from private_inputs import HERE, EFT, NAMES, configure

NS = "ExactFlickerTheorem.Research.TwinZeroTailAndTwoMergeLocks."
SHELF = EFT.parent / "EFT_Precomputed_Space/theorem_crystal"
ALLOWED = {"propext","Classical.choice","Quot.sound"}
BAN = re.compile(r"\b(sorry|admit|omega|decide|native_decide|bv_decide|grind|lia|axiom|maxRecDepth|maxHeartbeats|override|unsafe|extern|buchstab|rosserIwaniec|selbergLambda|tangent_pair_count|ZMod)\b")
TOOLCHAIN = "leanprover/lean4:v4.36.0-rc1"
ENV = dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN, PYTHONDONTWRITEBYTECODE="1", LEAN_NUM_THREADS="5")
ENV.pop("LEAN_PATH",None)
SCRATCH = HERE/".work"

def sha(path):
    with path.open("rb") as handle:
        digest = sha256()
        for chunk in iter(lambda: handle.read(1048576), b""):
            digest.update(chunk)
    return digest.hexdigest()


def run(args, cwd, env, src=None):
    proc = subprocess.run(args,cwd=cwd,env=env,input=src,text=True,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if proc.returncode:
        raise RuntimeError(proc.stdout[-4500:])
    return proc.stdout


def custody(final):
    hashes = "".join(f"{sha(p)}  {p.name}\n" for p in sorted(SHELF.glob("*_ro.sqlite")))
    assert len(hashes.splitlines()) == 6 and hashes == (HERE/"crystal_masters.sha256").read_text()
    for row in (HERE/"upstream.sha256").read_text().splitlines():
        h, rel = row.split(None,1)
        assert sha(EFT / rel)==h,rel
    if final:
        (HERE/"crystal_final.sha256").write_text(hashes)


def discrete_check():
    return """open Lean in
run_cmd do
  let env ← getEnv
  for nm in [@Real,@Complex,@Real.log] do
    if env.contains nm then throwError m!"imported {nm}"
  for m in env.header.moduleNames do
    if [@Mathlib.Data.Real,@Mathlib.Data.Complex,@Mathlib.Analysis].any (·.isPrefixOf m) then
      throwError m!"quarantined {m}"
    if [@RiemannHypothesis,@FiberSpace,@ES_Zeros,@FiveUP].any (·.isPrefixOf m) then
      throwError m!"excluded root {m}"
  logInfo m!"{env.header.moduleNames.size} imported modules. No real/complex declarations or Analysis imports."
""".replace("@",chr(96))


def builds(work, strict=True):
    label = 'Strict discrete closure' if strict else 'Unmodified upstream compatibility'
    env = dict(ENV,TMPDIR=str(work))
    tree = configure(work,strict,NAMES)
    dest = work/".lake/build/lib/lean"
    log = [label,run(["lean","--version"],work,env).strip()]
    assert bool(tree)==strict
    if tree:
        anchors = [m for m in tree if m.startswith(("TwinPrimes.Research.OneStepCRT.",
                   "TwinPrimes.Research.TwinGrowthAndResonanceLocks."))]
        assert len(anchors)==7 and all(tree[m][0]==tree[m][1] for m in anchors)
        assert [k.split(".")[-1] for k,(i,j) in tree.items() if i!=j]==["SeventeenVersionPn1AndResidueExtractionBridge"]
        (HERE/"import_provenance.txt").write_text("Module  production SHA-256  isolated SHA-256\n"+
            "".join(f"{m}  {i}  {j}\n" for m,(i,j) in tree.items()))
    edges = {}
    kinds, names = Counter(), []
    for m in NAMES:
        src = (work/(m+".lean")).read_text()
        edges[m]=re.findall(r"(?m)^import ([\w.]+)",src)
        assert "override" not in src
        assert "Classical" not in src and not re.search("sorry|admit|omega|decide|grind|lia|axiom|maxRecDepth|maxHeartbeats",src)
        assert len(src.splitlines()) < dict(zip(NAMES,(300,350,300,320)))[m] and not BAN.search(src),m
        assert not re.search("ℝ|ℂ|Real|Complex|RiemannHypothesis",src)
        assert re.findall(r"(?m)^set_option.*$",src)==["set_option autoImplicit false"]
        for kind,name in re.findall(r"(?m)^(theorem|def|abbrev|lemma|structure)\s+([\w.]+)",src):
            kinds[kind]+=1
            names.append(NS+name)
    assert len(names) == len(set(names))
    log.append(f"{len(names)} declarations {dict(kinds)}. Source checks PASS")
    print(label,"building",len(tree),"local dependencies",flush=True)
    build = run(["lake","build","TwinProof","--wfail"],work,env)
    log.append("lake build TwinProof --wfail PASS. "+build.strip().splitlines()[-1])
    env["LEAN_PATH"]=str(dest)
    log.append(f"{len(tree)} upstream files rebuilt privately. See import_provenance.txt.")
    for m in tree:
        f = dest/(m.replace(".","/")+".olean")
        assert f.is_file() and f.resolve().is_relative_to(dest)
    stdin = ["lean","-DwarningAsError=true","--stdin"]
    for m in NAMES:
        path = work/(m+".lean")
        obj = dest/(m+".olean")
        assert sha(path)==sha(HERE/path.name) and obj.resolve().is_relative_to(dest)
        run(["lake","env","lean","-D","warningAsError=true",path.name],work,env)
        run(["lake","env","leanchecker",m],work,env)
        audit = discrete_check()
        if not strict:
            audit = audit.replace(chr(96)+"RiemannHypothesis,", "").replace(
                "if [`FiberSpace", "if `RiemannHypothesis |>.isPrefixOf m then logInfo m!\"Discrete root {m}\"\n    if [`FiberSpace")
        msg = run(stdin,work,env,"import "+m+"\n"+audit).strip()
        log += [f"{m} {len(path.read_text().splitlines())} lines. -DwarningAsError=true + leanchecker PASS",
                f"source {sha(path)}  olean {obj.stat().st_size} bytes {sha(obj)}",msg]
        print(label,m,"PASS",flush=True)
    imports = "".join("import "+m+"\n" for m in NAMES)
    roots=",".join(chr(96)+m for m in NAMES)
    signatures=run(stdin,work,env,imports+"".join("#check @"+n+"\n" for n in names)+
        "".join("#print "+NS+n+"\n" for n in ("TwoObligationRows","mergeChannel","PairPlacement","twoMergeSurplus","lagBucket")))
    if strict:
        (HERE/"compiled_signatures.txt").write_text(signatures)
    else:
        assert signatures==(HERE/"compiled_signatures.txt").read_text()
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
    for m in NAMES:
        missing=[imp for imp in edges[m] if (m,imp) not in used]
        assert not missing,(m,missing)
        for imp in edges[m]:
            log.append(f"  {m} -> {imp} via {min(used[m,imp])}")
    log.append(f"Lean environment PASS {sum(map(len,edges.values()))} direct imports used")
    log+=[f"All {len(facts)} public axioms checks PASS under {sorted(ALLOWED)}", ax.strip()]
    print(log[-2],flush=True)
    if strict:
        (HERE/"compiled_axioms.txt").write_text(ax)
    else:
        assert ax == (HERE/"compiled_axioms.txt").read_text()
        (HERE/"stock_comparison.txt").write_text("\n".join(log)+"\n")
    return log


def dual_build():
    with TemporaryDirectory(dir=SCRATCH) as tmp:
        log=builds(Path(tmp))
    with TemporaryDirectory(dir=SCRATCH) as tmp:
        builds(Path(tmp),False)
    return log


def replay_twice():
    evaluator=HERE/"replay.py"
    initial=sha(evaluator)
    first=subprocess.check_output([sys.executable,"-B",evaluator],cwd=HERE,env=ENV)
    second=subprocess.check_output([sys.executable,"-B",evaluator],cwd=HERE,env=ENV)
    assert first==second and initial==sha(evaluator)
    (HERE/"receipt_zerotail.json").write_bytes(first)
    print("Sequential replay PASS",len(first),sha256(first).hexdigest(),flush=True)
    return first


def seal(log,receipt):
    assert receipt==(HERE/"receipt_zerotail.json").read_bytes()
    log.extend(["lake env lean -D warningAsError=true and lake env leanchecker passed on all four modules.",
                "Excluded roots checked. Stock compatibility build has matching signatures and axioms. See stock_comparison.txt.",
                f"Two byte-identical fresh replays. {len(receipt)} bytes, SHA-256 {sha256(receipt).hexdigest()}."])
    assert json.loads(receipt)["all_checks_ok"]
    log.append("Independent exact replay against sealed v3.51A PASS.")
    run([sys.executable,"-B","audit_crystal.py"], HERE, ENV)
    log.append("Private Crystal 4/4 required declarations, 4/4 grounded modules, zero unused imports and tombstones.")
    audit=json.loads(run([sys.executable,"-B",EFT/"Tracking/Build_Audits/audit_nff_research_lab.py",
                          ".","--mode","eft","--json","--require-receipt"],HERE,ENV))
    assert audit["passed"] and audit["violation_count"]==0, audit
    (HERE/"eft_audit.txt").write_text(json.dumps(audit,indent=2,sort_keys=True)+"\n")
    log.append("NFF-LAW-2c EFT receipt audit PASS. No violations.")
    custody(True)
    log.append("Six frozen master digests identical at entry and exit.")
    log.extend(f"{p.name} {sha(p)}" for p in sorted(HERE.glob("*.py")))
    (HERE/"kernel_audit.txt").write_text("\n".join(log)+"\n")
    entries=[f"{sha(p)}  {p.name}\n" for p in sorted(HERE.iterdir()) if p.is_file() and p.name!="SHA256SUMS"]
    (HERE/"SHA256SUMS").write_text("".join(entries))
    print("All audits passed",flush=True)


def main():
    assert __debug__ and set(NAMES)=={f.stem for f in HERE.glob("*.lean")}
    custody(False)
    SCRATCH.mkdir(exist_ok=True)
    seal(dual_build(),replay_twice())


if __name__=="__main__":
    main()
