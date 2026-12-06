"""Replay one positive incidence certificate and two isolated one-coordinate mutations."""
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
WITNESS = "witnesses/216_2_SYM_16.json"
INPUTS = ("generate.cpp", "receiver.py", "verify.py", WITNESS)
CHILD = """
import sys
import traceback
sys.path.insert(0, '.')
from verify import check
try:
    ok = check(sys.argv[1])
except AssertionError as exc:
    frame = traceback.extract_tb(exc.__traceback__)[-1]
    if frame.name != 'check' or not (frame.line or '').startswith('assert exact_check('):
        raise
    print('REJECTED_BY_EXACT_WITNESS_CHECK')
    sys.exit(1)
if ok is not True:
    raise RuntimeError('Unexpected checker result')
print('PASS')
"""


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def trial(directory, temp, expected):
    result = subprocess.run(
        [sys.executable, "-I", "-B", "-c", CHILD, Path(WITNESS).name],
        cwd=directory, env={**os.environ, "TMPDIR": str(temp), "OPENBLAS_NUM_THREADS": "1"},
        text=True, capture_output=True, timeout=90,
    )
    expected_rc = 0 if expected == "PASS" else 1
    if result.returncode != expected_rc or result.stdout.strip() != expected:
        raise RuntimeError(f"Unexpected verification result ({result.returncode}): {result.stdout} {result.stderr}")
    return {"exit_code": result.returncode, "verdict": expected}


def main():
    original_hashes = {name: digest(HERE / name) for name in INPUTS}
    with TemporaryDirectory(prefix="saito_collar_mutation_") as workspace:
        temp = Path(workspace, "compiler_tmp")
        temp.mkdir()
        copy = Path(workspace, "detached")
        for name in INPUTS:
            dest = copy / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(HERE / name, dest)
        if any(temp.iterdir()) or any(digest(copy / name) != h for name, h in original_hashes.items()):
            raise RuntimeError("Detached input or compiler cache initialization failed")
        witness = copy / WITNESS
        original = witness.read_bytes()
        obj = json.loads(original)
        if (obj["receipt"]["minimum"], obj["x"]["-1"], obj["y"]["1"]) != ("5/4", "5/4", "1"):
            raise ValueError("Unexpected mutation witness")
        baseline = trial(copy, temp, "PASS")
        exe = temp / ("saito_v17_collar_" + original_hashes["generate.cpp"][:16])
        if not exe.is_file() or not os.access(exe, os.X_OK):
            raise RuntimeError("The fresh generator was not compiled")

        rejected = []
        for side, key, replacement in (("x", "-1", "0"), ("y", "1", "5/4")):
            mutated = json.loads(original)
            previous = mutated[side][key]
            mutated[side][key] = replacement
            witness.write_text(json.dumps(mutated, separators=(",", ":")) + "\n")
            rejection = trial(copy, temp, "REJECTED_BY_EXACT_WITNESS_CHECK")
            rejected.append({**rejection, "coordinate": [side, key], "before": previous,
                             "after": replacement, "sha256": digest(witness)})
        witness.write_bytes(original)
        restored = trial(copy, temp, "PASS")
        total_mass = sum(Fraction(v) for v in obj["x"].values())
    if any(digest(HERE / name) != h for name, h in original_hashes.items()):
        raise RuntimeError("Live inputs changed during the detached experiment")
    receipt = {
        "evidence_class": "CERTIFIED_FINITE", "control_type": "coding_artifact", "N": 216, "W": 2, "collar": "SYM(15/16)",
        "target_label_queries": 0, "exact_minimum": "5/4", "input_sha256": original_hashes,
        "fresh_compilation": True, "baseline": baseline, "mutations": rejected, "restored": restored,
        "normalization_total": str(total_mass), "primal_mutant_total": str(total_mass - Fraction(5, 4)),
        "dual_mutant_objective": str(Fraction(5, 4) + total_mass / 4), "live_inputs_unchanged": True,
    }
    output = HERE.parent / "receipts" / "collar_mutation.json"
    output.parent.mkdir(exist_ok=True)
    output.write_text(json.dumps(receipt, sort_keys=True, separators=(",", ":")) + "\n")
    print("PASS collar witness, two rejected one-coordinate mutations, restored witness")


if __name__ == "__main__":
    main()
