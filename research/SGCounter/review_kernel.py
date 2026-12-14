"""Replay the exact receiving modules using the compiler identified by their object headers."""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
PREFIX = "RiemannHypothesis.Research."
DECLARATIONS = {
    "SiegelQuotientZoneRatioAndShiftParityBridge": [
        "quotientZone_disjoint_splitPrime_injection_ratio",
        "siegelZero_excluded_of_splitPrime_harmonic_floor",
        "rough_shiftParity_flips_force_window_splitPrimes",
        "siegel_specificSolutions_epstein_primeEx_and_quotientRatio_master"],
    "OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction": [
        "exactFlickerMDTower_eq_exact_series",
        "universal_siegel_zero_finite_point_reduction_all_D"],
    "AllEvenOrderSiegelCertAndNormalizedCollarEngine": [
        "allEvenOrder_rectCert_sound_and_batch22_order6_bridge"],
}


def main():
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                     cwd=ROOT, text=True).strip().split(os.pathsep)
    pinned = (ROOT / "lean-toolchain").read_text().strip()
    print("Project pin", pinned, flush=True)
    for module, names in DECLARATIONS.items():
        relative = Path("RiemannHypothesis", "Research", module)
        src = (ROOT / relative).with_suffix(".lean")
        obj = next(o for lib in search if (o := (Path(lib) / relative).with_suffix(".olean")).is_file())
        header = obj.read_bytes()[:40]
        if header[:5] != b"olean":
            raise ValueError(obj)
        version = header[7:].split(b"\0", 1)[0].decode()
        tool = Path(subprocess.check_output(
            ["elan", "which", "lean"],
            env={**os.environ, "ELAN_TOOLCHAIN": "leanprover/lean4:v" + version},
            cwd=ROOT, text=True).strip())
        project_tools = subprocess.check_output(["lean", "--print-prefix"],
                                                cwd=ROOT, text=True).strip()
        libs = [str(tool.parent.parent / "lib/lean") if p == project_tools + "/lib/lean" else p
                for p in search]
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(libs)}
        print(module, version, sha256(src.read_bytes()).hexdigest(), flush=True)
        subprocess.run([tool, "-DwarningAsError=true", src], cwd=ROOT, env=env, check=True)
        subprocess.run([tool.with_name("leanchecker"), "-v", PREFIX + module],
                       cwd=ROOT, env=env, check=True)
        query = "import " + PREFIX + module + "\n"
        namespace = "ExactFlickerTheorem." + PREFIX + module + "."
        query += "".join("#print axioms " + namespace + name + "\n" for name in names)
        output = subprocess.check_output([tool, "--stdin"], input=query,
                                         cwd=ROOT, env=env, text=True)
        audits = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", output)
        if [name for name, _ in audits] != [namespace + name for name in names]:
            raise ValueError(output)
        for name, raw in audits:
            axioms = {s.strip() for s in raw.split(",")}
            if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError((name, axioms))
            print(name, sorted(axioms), flush=True)


if __name__ == "__main__":
    main()
