"""Build the v3.57 Pair A modules and check proof terms, declarations and custody."""
import sys
sys.dont_write_bytecode = True
from collections import Counter
from hashlib import sha256
import ast
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
HERE = Path(__file__).resolve().parent
EFT = HERE.parents[1]
LIB = Path.home() / 'VirtualFiles/Lake/NewMagik'
NAMES = ('SmoothstepW11W13AndPoleSubReceiver', 'VanishingBoundaryEulerMaclaurinBound', 'AppellLaguerreAnnihilationAndEnvelopeBridge', 'FejerB1L3FiveTimes19PrimorialCert')
NS = "ExactFlickerTheorem.Research.V357AnalyticSeamConsolidation."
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
    assert all((p.stat().st_mode & 0o777)==0o444 for p in SHELF.glob("*_ro.sqlite"))
    for row in (HERE/"upstream.sha256").read_text().splitlines():
        h, rel = row.split(None,1)
        assert sha(EFT / rel)==h,rel
    if final:
        (HERE/"crystal_final.sha256").write_text(hashes)


def configure(work):
    assert work.is_relative_to(HERE)
    dest = work/'.lake/build/lib/lean'
    dest.mkdir(parents=True)
    for base in [LIB / "build/lib/lean", *sorted((LIB / "packages").glob("*/.lake/build/lib/lean"))]:
        for f in base.iterdir():
            to = dest/f.name
            if not (to.exists() or to.is_symlink() or f.name.split('.')[0] in NAMES):
                to.symlink_to(f)
    for m in NAMES:
        (work/(m+'.lean')).write_bytes((HERE/(m+'.lean')).read_bytes())
    roots = ', '.join(chr(96)+m for m in NAMES)
    (work/'lakefile.lean').write_text('import Lake\nopen Lake DSL\npackage pair357\nlean_lib PairProof where\n  roots := #['+roots+']\n')
    return dest


def builds(work):
    env = dict(ENV,TMPDIR=str(work))
    dest = configure(work)
    label = "v3.57 Pair A / P5-RH-GRH-V357B-EM-LAGUERRE-FEJER5X19"
    log = [label,run(["lean","--version"],work,env).strip()]
    limits = dict(zip(NAMES,(400,400,400,400)))
    edges = {}
    kinds, names = Counter(), []
    for m in NAMES:
        src = (work/(m+".lean")).read_text()
        edges[m]=re.findall(r"(?m)^(?:public )?import ([\w.]+)",src)
        assert "override" not in src and "open scoped Classical" not in src
        assert not re.search("sorry|admit|omega|decide|grind|lia|axiom|maxRecDepth|maxHeartbeats",src)
        assert len(src.splitlines()) < limits[m] and not BAN.search(src),m
        assert re.findall(r"(?m)^set_option.*$",src)==["set_option autoImplicit false"]
        for kind,name in re.findall(r"(?m)^(?:noncomputable )?(theorem|def|abbrev|lemma|structure|instance|inductive)\s+([\w.]+)",src):
            kinds[kind]+=1
            names.append(NS+name)
            if kind=="inductive":
                names.extend(NS+name+"."+t for t in ("zeta","chi4","chi12","gauss","realQuad"))
    assert len(names)==len(set(names))
    log.append(f"{len(names)} declarations {dict(kinds)}. Source checks PASS")
    print(label,"building",len(NAMES),"modules",flush=True)
    build=run(["lake","build","PairProof","--wfail"],work,env)
    log.append("lake build PairProof --wfail PASS. "+build.strip().splitlines()[-1])
    env["LEAN_PATH"]=str(dest)
    stdin = ["lean","-DwarningAsError=true","--stdin"]
    for m in NAMES:
        path = work/(m+".lean")
        obj = dest/(m+".olean")
        assert sha(path)==sha(HERE/path.name) and obj.resolve().is_relative_to(dest)
        run(["lake","env","lean","-D","warningAsError=true",path.name],work,env)
        run(["lake","env","leanchecker",m],work,env)
        log += [f"{m} {len(path.read_text().splitlines())} lines. -DwarningAsError=true + leanchecker PASS",
                f"source {sha(path)}  olean {obj.stat().st_size} bytes {sha(obj)}"]
        print(label,m,"PASS",flush=True)
    imports = "".join("import "+m+"\n" for m in NAMES)
    roots=",".join(chr(96)+m for m in NAMES)
    signatures=run(stdin,work,env,imports+"open "+NS[:-1]+"\n"+
        "".join("#check @"+n+"\n" for n in names)+
        "".join("#print "+NS+n+"\n" for n in ("EMData","FiniteEMCheck","PoleSubFactoredBudget","emNonCircularBound","emRadius","diagonalModel","edgeModel"))+
        "".join("#check "+n+"\n" for n in ("disk_of_polesub_factored_budget_v357",
             "zeta_sub_polesub_le_em_noncircular_bound","disk_of_checked","disk_of_em","disk_of_em_bc",
             "jensen_of_appell_laguerre_defect_envelope","v_pole_5x19primorial_and_fejer_b1_051_capstone")))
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
    for m in NAMES:
        missing=[imp for imp in edges[m] if (m,imp) not in used]
        assert not missing,(m,missing)
        for imp in edges[m]:
            log.append(f"  {m} -> {imp} via {min(used[m,imp])}")
    log.append(f"Lean environment PASS {sum(map(len,edges.values()))} direct imports used")
    log+=[f"All {len(facts)} source declaration dependency checks PASS under {sorted(ALLOWED)}", ax.strip()]
    print(log[-2],flush=True)
    (HERE/"compiled_axioms.txt").write_text(ax)
    return log


def verify():
    with TemporaryDirectory(dir=SCRATCH) as tmp:
        return builds(Path(tmp))


def replay_twice():
    evaluator=HERE/"replay.py"
    tree=ast.parse(evaluator.read_text())
    assert not any((isinstance(x,ast.Constant) and isinstance(x.value,(float,complex)))
                   or (isinstance(x,ast.Name) and x.id in ("float","complex")) for x in ast.walk(tree))
    initial={p:sha(p) for p in HERE.glob("*.py")}
    first=subprocess.check_output([sys.executable,"-B",evaluator],cwd=HERE,env=ENV)
    second=subprocess.check_output([sys.executable,"-B",evaluator],cwd=HERE,env=ENV)
    assert first==second, "replay byte mismatch"
    assert initial=={p:sha(p) for p in HERE.glob("*.py")}, "scripts changed during replay"
    (HERE/"receipt_rh_grh_v357b.json").write_bytes(first)
    print("Sequential replay PASS",len(first),sha256(first).hexdigest(),flush=True)
    return first


def seal(log,receipt):
    assert receipt==(HERE/"receipt_rh_grh_v357b.json").read_bytes()
    log.extend(["lake env lean -D warningAsError=true and lake env leanchecker passed on all four modules.",
                f"Two byte-identical fresh replays. {len(receipt)} bytes, SHA-256 {sha256(receipt).hexdigest()}."])
    data = json.loads(receipt)
    assert data["all_checks_ok"]
    log.append("Exact operator counts " + json.dumps(data["native_operator_receipts"],sort_keys=True))
    for k,row in data["summary"].items():
        log.append(k+" "+json.dumps({a:b for a,b in row.items() if a.startswith(("ON_","OFF_"))},sort_keys=True))
    log.append("EM radii, ramps, rational fixed point, Fejer and pinned survey cross-checks PASS.")
    run([sys.executable,"-B","audit_crystal.py"], HERE, ENV)
    log.append("Private Crystal 4/4 required declarations, 4/4 modules indexed, zero unused imports and tombstones.")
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
    ENV["TMPDIR"] = str(SCRATCH)
    seal(verify(),replay_twice())


if __name__=="__main__":
    main()
