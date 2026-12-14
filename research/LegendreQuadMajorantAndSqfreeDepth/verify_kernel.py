"""Build the strict discrete closure and compare every public type to stock Lean."""
import sys
sys.dont_write_bytecode = True
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from private_inputs import HERE, EFT, NAMES, configure
from replay import MISSION

NS = "ExactFlickerTheorem.Research.LegendreQuadMajorantAndSqfreeDepth."
SHELF = EFT.parent / "EFT_Precomputed_Space/theorem_crystal"
SURVEY = EFT / "research/v3_47A_Legendre_AdaptiveGeode_Survey4_Lab/receipt_v3_47A.json"
SURVEY_SHA = "65495b02ef428ca54b168b83095d6db5fde18ce65e60670bda6e05282d086622"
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
    assert sha(SURVEY)==SURVEY_SHA
    if final:
        (HERE/"crystal_final.sha256").write_text(hashes)


def discrete_check(strict):
    return """open Lean in
run_cmd do
  let env ← getEnv
  for nm in [@Real,@Complex,@Real.log] do
    if env.contains nm then throwError m!"imported {nm}"
  for m in env.header.moduleNames do
    if [@Mathlib.Data.Real,@Mathlib.Data.Complex,@Mathlib.Analysis].any (·.isPrefixOf m) then
      throwError m!"quarantined {m}"
    if (@RiemannHypothesis).isPrefixOf m then
      MODE m!"stock-only path {m}"
  logInfo m!"{env.header.moduleNames.size} imported modules. No real/complex declarations or Analysis imports."
""".replace("@",chr(96)).replace("MODE","throwError" if strict else "logInfo")


def builds(work,strict):
    label = "Strict" if strict else "Production comparison"
    env = dict(ENV,TMPDIR=str(work))
    tree = configure(work,strict,NAMES)
    dest = work/".lake/build/lib/lean"
    log = [label,run(["lean","--version"],work,env).strip()]
    if strict:
        assert tree and all(i==j for m,(i,j) in tree.items() if m.endswith((
            "PureRatSelbergQuadFormMajorant","AdaptiveEvenGeodeRelayCapstone","Gem07cEvenGeodeMajorant",
            "TransposedSingleQuotientLPF","LegendreM7AShieldBridgeCapstone")))
        (HERE/"import_provenance.txt").write_text("Module  production SHA-256  isolated SHA-256\n"+
            "".join(f"{m}  {i}  {j}\n" for m,(i,j) in tree.items()))
    kinds, names = Counter(), []
    for m in NAMES:
        src = (work/(m+".lean")).read_text()
        assert len(src.splitlines()) < 450 and not BAN.search(src),m
        assert not re.search("ℝ|ℂ|Real|Complex|RiemannHypothesis",src)
        assert re.findall(r"(?m)^set_option.*$",src)==["set_option autoImplicit false"]
        for kind,name in re.findall(r"(?m)^(theorem|def|abbrev|lemma)\s+([\w.]+)",src):
            kinds[kind]+=1
            names.append(NS+name)
    assert len(names) == len(set(names))
    log.append(f"{len(names)} declarations {dict(kinds)}. Source checks PASS")
    print(label,"building",len(tree),"local dependencies",flush=True)
    build = run(["lake","build","LegProof","--wfail"],work,env)
    log.append("lake build LegProof --wfail PASS. "+build.strip().splitlines()[-1])
    env["LEAN_PATH"]=str(dest)
    for m in tree:
        f = dest/(m.replace(".","/")+".olean")
        assert f.is_file() and f.resolve().is_relative_to(dest)
    stdin = ["lean","-DwarningAsError=true","--stdin"]
    for m in NAMES:
        path = work/(m+".lean")
        obj = dest/(m+".olean")
        assert sha(path)==sha(HERE/path.name) and obj.resolve().is_relative_to(dest)
        run(["lean","-DwarningAsError=true",path.name],work,env)
        run(["leanchecker",m],work,env)
        msg = run(stdin,work,env,"import "+m+"\n"+discrete_check(strict)).strip()
        log += [f"{m} {len(path.read_text().splitlines())} lines. -DwarningAsError=true + leanchecker PASS",
                f"source {sha(path)}  olean {obj.stat().st_size} bytes {sha(obj)}",msg]
        print(label,m,"PASS",flush=True)
    imports = "".join("import "+m+"\n" for m in NAMES)
    types = run(stdin,work,env,imports+"".join("#check @"+nm+"\n" for nm in names)+
                "#print "+NS+"Cap2TroughBudget\n")
    certs = run(stdin,work,env,imports+"".join("#print axioms "+nm+"\n" for nm in names))
    rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)",certs)
    assert len(rows)==len(names) and {x for x,_ in rows}==set(names)
    assert all(set(re.findall(r"[\w.]+",v)) <= ALLOWED for _,v in rows)
    log += [f"{len(rows)} axiom audits PASS. Allowed {sorted(ALLOWED)}",certs.strip()]
    return log, types, certs


def survey_compare(data):
    source = json.loads(SURVEY.read_bytes())
    table = source["track_2_symbolic_upper_envelopes"]["B_pure_rat_selberg_quad_form"]
    addr = source["track_3_bilinear_cancellation_and_2d_geodes"]
    scale = 1000000000000
    def rounded(q):
        return Q((q.numerator*scale + q.denominator//2)//q.denominator,scale)
    log = ["Source SHA-256 "+SURVEY_SHA]
    for row in data["stages"]:
        n,P = row["n"],row["blockPure"]
        k = "n%d_W%d"%(n,row["W"])+("_wit" if n==7 else "")
        assert table[k]["t"]==row["t"] and table[k]["blockPure"]==P
        exact = row["EFT_ON"]["survey"]
        ref, = [r for r in table[k]["by_D_cut"] if r["D_cut"]==exact["D_cut"]]
        for key in ("D_card","G_exact","main_over_P","quad_over_P","coh_err_over_P"):
            assert exact[key]==ref[key], (n,key)
        main = Q(*exact["main_over_P"])
        tri = Q(*exact["tri_err_over_P"])
        assert rounded(tri)==Q(*ref["tri_err_over_P"])
        assert rounded(main)+rounded(tri)==Q(*ref["main_plus_tri_over_P"])
        if n>=4:
            r = addr[k]
            assert r["physical_address_multiplicity"]["mult_histogram"]==row["physical_fibers"]
            assert r["nonadditive_2d_geodes"]["P5_2D_diag_m2_over_9"]==row["spill_profile"]["P5_2D_diag_m2_over_9"]
            assert r["spill4"]==row["spill_profile"]["spill4"] and r["cap2set_N"]==row["cap2Card"]
            if n<7:
                off=r["eft_off_cap1_cap4_baselines"]
                assert (off["cap1_per_pair_ceil"],off["cap4_coarse_ashell_1x"])==(row["EFT_OFF"]["Cap1"],row["EFT_OFF"]["Cap4"])
        log.append(f"Stage {n} t={row['t']} D={exact['D_cut']}. Exact Gram and survey rounding PASS.")
    return log


def check_replays(env):
    def reject(x):
        raise ValueError(x)
    cmd=[sys.executable,"-B","replay.py"]
    a,b = [subprocess.check_output(cmd,cwd=HERE,env=env) for _ in range(2)]
    assert a==b
    data=json.loads(a,parse_float=reject,parse_constant=reject)
    assert data["mission"]==MISSION and data["all_checks_ok"] is True
    assert a==(json.dumps(data,indent=2,sort_keys=True)+"\n").encode()
    results = survey_compare(data)
    (HERE/"receipt_v347b.json").write_bytes(a)
    return [f"2 sequential replays identical. {len(a)} bytes {sha256(a).hexdigest()}",*results]


def main():
    assert __debug__ and set(p.stem for p in HERE.glob("*.lean"))==set(NAMES)
    SCRATCH.mkdir(exist_ok=True)
    custody(False)
    env=dict(ENV,TMPDIR=str(SCRATCH))
    with TemporaryDirectory(dir=SCRATCH) as tmp:
        logs, sig, ax = builds(Path(tmp),True)
    with TemporaryDirectory(dir=SCRATCH) as tmp:
        stock, sig2, ax2 = builds(Path(tmp),False)
    assert sig==sig2 and ax==ax2
    (HERE/"compiled_signatures.txt").write_text(sig)
    (HERE/"stock_comparison.txt").write_text("\n".join(stock)+"\n")
    logs.append("Production comparison passed all types and axiom checks. See stock_comparison.txt for the stock-only import.")
    print("Replaying twice",flush=True)
    logs.extend(check_replays(env))
    run([sys.executable,"-B","audit_crystal.py"],HERE,env)
    logs.append("Scratch Crystal PASS. 4/4 required, 3/3 grounded, zero unused imports or tombstones.")
    audit=json.loads(run([sys.executable,"-B",EFT/"Tracking/Build_Audits/audit_nff_research_lab.py",
                           ".","--mode","eft","--require-receipt","--json"],HERE,env))
    assert audit["passed"] and audit["violation_count"]==0
    (HERE/"eft_audit.txt").write_text(json.dumps(audit,indent=2,sort_keys=True)+"\n")
    logs.append("EFT mode PASS. Zero violations.")
    custody(True)
    logs.append("Frozen master digests unchanged 6/6.")
    logs.extend(f"{p.name} {sha(p)}" for p in sorted(HERE.glob("*.py")))
    (HERE/"kernel_audit.txt").write_text("\n".join(logs)+"\n")
    print("Checks complete",flush=True)


if __name__=="__main__":
    main()
