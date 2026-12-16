"""Verify independent fresh processes and pin imports to the upstream manifests."""
from hashlib import sha256
import ast
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
UP = HERE.parent


def sources():
    scripts = [UP/"replay.py",UP/"ComplementPressure/physical.py",HERE/"verify_replay.py",
               UP/"LabelOccupancy/check_occupancy.py",HERE/"check_inventory.py",HERE/"check_sections.py",HERE/"check_transfer.py",UP/"SharedPairPressure/paired_pressure.py"]
    hashes = {}
    for path in scripts:
        digest = sha256(path.read_bytes()).hexdigest()
        if path.parent != HERE:
            assert f"{digest}  {path.name}" in (path.parent/"SHA256SUMS").read_text().splitlines()
        hashes[path.relative_to(UP).as_posix()] = digest
        tree = ast.parse(path.read_text())
        for node in ast.walk(tree):
            if isinstance(node,ast.Constant):
                assert type(node.value).__name__ not in ("float","complex")
            if isinstance(node,ast.Name):
                assert node.id not in ("float","complex")
    anchor=UP/"SharedPairPressure/receipt_pairs.json"
    digest=sha256(anchor.read_bytes()).hexdigest()
    assert f"{digest}  {anchor.name}" in (anchor.parent/"SHA256SUMS").read_text().splitlines()
    hashes[anchor.relative_to(UP).as_posix()]=digest
    control=UP/"SharedPairPressure/Controls/receipt_controls.json"
    dig=sha256(control.read_bytes()).hexdigest()
    assert f"{dig}  {control.name}" in (control.parent/"SHA256SUMS").read_text().splitlines()
    hashes[control.relative_to(UP).as_posix()]=dig
    return hashes


def run(seed):
    return subprocess.check_output([sys.executable,"-B","check_sections.py"],cwd=HERE,timeout=300,
        env=dict(os.environ, PYTHONHASHSEED=str(seed)))


if __name__ == "__main__":
    assert __debug__
    files = sources()
    first = run(0)
    print("Pass 1",len(first),flush=True)
    assert first == run(17) and files == sources()
    assert json.loads(first)["all_checks_ok"]
    (HERE/"receipt_shear.json").write_bytes(first)
    audit = dict(processes=2,hash_seeds=[0,17],byte_identical=True,bytes=len(first),
                 sha256=sha256(first).hexdigest(),sources=files)
    (HERE/"replay_audit.txt").write_text(json.dumps(audit,sort_keys=True,indent=2)+"\n")
    print("Pass 2",audit["sha256"],flush=True)
