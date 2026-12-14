"""Private, single Lake build. The production checkout and Crystal masters stay read-only."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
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
LIB = Path(os.getenv("EFT_LAKE", Path.home() / "VirtualFiles/Lake/NewMagik"))
MODULES = [
    "ZeroSieveAsymptoticO1Closure",
    "GreedyConservationDualLP",
    "ExtremisEvenGeodeOffDiagMajorant",
    "PureRatSelbergQuadFormMajorant"
]
NS = "ExactFlickerTheorem.Research.GoldbachO1GreedyDualOffDiag."
BAN = re.compile(r"\b(sorry|admit|omega|decide|native_decide|bv_decide|grind|lia|axiom|maxRecDepth|maxHeartbeats|override|unsafe|extern)\b")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(args, work, env, src=None):
    r = subprocess.run(args, cwd=work, env=env, input=src, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode:
        raise RuntimeError(r.stdout[-6000:])
    return r.stdout


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def reject_float(s):
    raise ValueError(s)


def replay(env):
    cmd = [sys.executable, "-B", HERE / "verify_gb_v339b.py"]
    a, b = [subprocess.check_output(cmd, cwd=HERE, env=env) for _ in range(2)]
    assert a == b == (HERE / "receipt_gb_v339b.json").read_bytes()
    data = json.loads(a, parse_float=reject_float, parse_constant=reject_float)
    assert data["all_checks_ok"] and data["mission"] == "P3-GB-V339B-O1-GREEDY-DUAL-OFFDIAG"
    assert (json.dumps(data, indent=2, sort_keys=True) + "\n").encode() == a
    print("Two replays match the sealed receipt", flush=True)
    return [f"Replays 2/2 integer JSON {len(a)} bytes {sha256(a).hexdigest()}",
            *[f"{p.name} {digest(p)}" for p in sorted(HERE.glob("*.py"))]]


TYPES = """set_option autoImplicit false
namespace ExactFlickerTheorem.Research.GoldbachO1GreedyDualOffDiag
#check @extremis_linearZero_le_sqrt_div_s
#check @greedy_conservation_dual_linear_and_sq_bounds
#check @extremis_even_geode_linear_and_offdiag_pair_majorant
#check @quad_form_2d_upper_majorant_pure_rat
#check @extremis_double_hit_unique_pair
#check @extremis_gpf_dbl_card_le_choose_top_band
#check @extremis_sum_cap
#check @linearZero_two_sqrt
#check @linearZero_decay_of_sqrt_supply
#check @lagrangian_linear_conservation_bound
#check @convex_sq_conservation_bound
#check @convex_offdiag_conservation_bound
#check @greedy_pure_pair
#check @greedy_binary_after_prefix
#check @greedy_joint_after_prefix
#check @right_shear
#check @armRightCount_le_even_geode_of_clear
#check @armRightCount_le_even_geode
#check @ordered_pairs_no_reuse
#check @offDiag_card_le_geode_offdiag
#check @extremis_w5_depth_le_8
#check @late_cofactor_birth_bound
#check @depth_eight_full_bank
#check @lcm_expansion
#check @lcm_covers_arms
#check @kernel_expansion
#check @kernel_diagonal
#check @complete_squares
#check @best_abs_le_one
end ExactFlickerTheorem.Research.GoldbachO1GreedyDualOffDiag
"""

ENV = """open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let leaks := mods.filter fun m => (`Mathlib.Data.Real).isPrefixOf m ||
    (`Mathlib.Data.Complex).isPrefixOf m || (`Mathlib.Analysis.Real).isPrefixOf m ||
    (`Mathlib.Analysis.Complex).isPrefixOf m
  if mods.any fun n => n.toString.contains "PrimeNumberTheorem" then
    throwError "PNT import"
  if env.contains `Complex then
    throwError "Complex import"
  if (env.contains `Real || env.contains `Complex || !leaks.isEmpty) then
    throwError m!"transitive quarantine leak {leaks}"
  logInfo m!"{mods.size} transitive imports, Real={env.contains `Real} Complex={env.contains `Complex} real/complex modules={leaks.size}, no PNT module"
"""

def verify(work, env):
    dest = work / ".lake/build/lib/lean"
    dest.mkdir(parents=True, exist_ok=True)
    for root in [LIB / "build/lib/lean", *sorted((LIB / "packages").glob("*/.lake/build/lib/lean"))]:
        for src in root.iterdir():
            assert src.name.split(".")[0] not in MODULES
            link = dest / src.name
            if not link.exists() and not link.is_symlink():
                link.symlink_to(src)
    roots = ", ".join(chr(96) + m for m in MODULES)
    (work / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage gbv339b\n"
                                        "lean_lib GoldbachV339BProof where\n  roots := #[" + roots + "]\n")
    decls, kinds = [], Counter()
    for mod in MODULES:
        path = HERE / (mod + ".lean")
        src = path.read_text()
        assert len(src.splitlines()) < 900 and not BAN.search(src), mod
        assert all(t not in src for t in ("ℝ","ℂ","sorry","admit","omega","decide","grind",
                                          "lia","axiom","maxRecDepth","maxHeartbeats"))
        assert re.findall(r"(?m)^set_option.*$", src) == ["set_option autoImplicit false"]
        for line in src.splitlines():
            for kind, name in re.findall(r"(?m)^(?:noncomputable )?(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([\w.]+)", line):
                decls.append(NS + name)
                kinds[kind] += 1
        if not (work / path.name).exists() or digest(path) != digest(work / path.name):
            shutil.copyfile(path, work / path.name)
    log = [run(["lean", "--version"], work, env).strip(), str(dict(kinds))]
    print(run(["lake", "build", "GoldbachV339BProof", "--wfail"], work, env)[-500:], flush=True)
    log.append("Private lake build GoldbachV339BProof --wfail PASS")
    env = dict(env, LEAN_PATH=str(dest))
    def check(mod):
        file = work / (mod + ".lean")
        artifact = dest / (mod + ".olean")
        with ThreadPoolExecutor(max_workers=2) as pool:
            ck = pool.submit(run, ["leanchecker", mod], work, env)
            run(["lake", "env", "lean", "-D", "warningAsError=true", mod + ".lean"], work, env)
            ck.result()
        assert artifact.is_file() and not artifact.is_symlink()
        assert digest(file) == digest(HERE / file.name)
        print(mod, "leanchecker PASS", flush=True)
        return (f"{mod} {len(file.read_text().splitlines())} lines  lake env lean -D warningAsError=true PASS  leanchecker PASS\n"
                f" source {digest(file)}\n olean {artifact.stat().st_size} bytes {digest(artifact)}")
    with ThreadPoolExecutor(max_workers=2) as pool:
        log.extend(pool.map(check, MODULES))
    stdin = ["lean", "-DwarningAsError=true", "--stdin"]
    imports = "".join(f"import {mod}\n" for mod in MODULES)

    signatures = run(stdin, work, env, imports+TYPES)
    log.append(signatures.strip())
    log.append("Expanded target type check PASS")
    for mod in MODULES:
        src = f"import {mod}\n" + ENV
        log.append(mod + " " + run(stdin, work, env, src).strip())
        print(log[-1], flush=True)
    result = run(stdin, work, env, imports + "".join("#print axioms " + d + "\n" for d in decls))
    facts = re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", result)
    assert len(facts) == len(decls) and set(decls) == {n for n, _ in facts}, result
    assert len(set(decls)) == len(decls)
    for target in (
        "extremis_linearZero_le_sqrt_div_s",
        "greedy_conservation_dual_linear_and_sq_bounds",
        "extremis_even_geode_linear_and_offdiag_pair_majorant",
        "quad_form_2d_upper_majorant_pure_rat",
    ):
        print(target, dict(facts)[NS+target], flush=True)
    assert all(set(re.findall(r"[\w.]+", names)) <= ALLOWED for _, names in facts)
    log += [f"{len(facts)} named declarations audited against {sorted(ALLOWED)}", result.strip()]
    print(log[-2], flush=True)
    return log


def main():
    assert __debug__ and {p.stem for p in HERE.glob("*.lean")} == set(MODULES)
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0-rc1", PYTHONDONTWRITEBYTECODE="1")
    env.pop("LEAN_PATH", None)
    base = HERE / ".work/.lake"
    base.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=base) as scratch:
        log = verify(Path(scratch), dict(env, TMPDIR=scratch))
    env["TMPDIR"] = str(base)
    log.extend(replay(env))
    run([sys.executable, "-B", HERE / "audit_crystal.py"], HERE, env)
    audit = json.loads(run([sys.executable, "-B", EFT / "Tracking/Build_Audits/audit_nff_research_lab.py",
                            ".", "--mode", "eft", "--require-receipt", "--json"], HERE, env))
    assert audit["passed"] and audit["violation_count"] == 0, audit
    (HERE / "eft_audit.txt").write_text(json.dumps(audit, indent=2, sort_keys=True) + "\n")
    log.extend(["EFT audit PASS 0 violations", "Private Crystal PASS full coverage, 0 unused, 0 tombstones"])
    print("EFT + Crystal PASS. Comparing master hashes", flush=True)
    c_report = json.loads((HERE / "crystal_audit.txt").read_text())
    launch = c_report["master_verification"]["crystal_masters.sha256"]["matching"]
    log.append(f"Since mission start {launch}/6 match. Changed {c_report['launch_exceptions']}.")
    assert launch == 6
    log.append("Comparing against the recorded closing hashes.")
    result = run(["sha256sum", "-c", str(HERE / "crystal_final.sha256")], EFT, env)
    assert result.count(": OK") == 6
    log.append(result.strip())
    (HERE / "kernel_audit.txt").write_text("\n".join(log) + "\n")
    print(f"{launch}/6 since launch, 6/6 unchanged during final seal", flush=True)


if __name__ == "__main__":
    main()
