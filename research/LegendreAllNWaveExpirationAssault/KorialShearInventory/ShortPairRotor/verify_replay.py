"""Verify independent fresh processes and pin imports to the upstream manifests."""
from hashlib import sha256
import ast
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
UP = HERE.parents[1]


def sources():
    scripts = [UP/"replay.py",UP/"ComplementPressure/physical.py",HERE/"verify_replay.py",
               UP/"LabelOccupancy/check_occupancy.py",HERE.parent/"check_inventory.py",HERE.parent/"TensorRectangles/check_rectangles.py",HERE/"check_short.py",HERE/"check_bank.py",
               HERE/"check_prefix.py",HERE/"check_square_grid.py",HERE/"check_volume.py",HERE/"check_ladder.py",HERE.parent/"BilateralRotorProbe/fold.py",HERE.parent/"LongLag/check_long.py",HERE.parent/"LongLag/check_mates.py",UP/"SharedPairPressure/paired_pressure.py"]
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
    anchor=HERE.parent/"LowerPairShear/receipt_depth_pairs.json"
    digest=sha256(anchor.read_bytes()).hexdigest()
    assert f"{digest}  {anchor.name}" in (anchor.parent/"SHA256SUMS").read_text().splitlines()
    hashes[anchor.relative_to(UP).as_posix()]=digest
    return hashes


def run(seed,script):
    return subprocess.check_output([sys.executable,"-B",script],cwd=HERE,timeout=420,
        env=dict(os.environ, PYTHONHASHSEED=str(seed)))


if __name__ == "__main__":
    assert __debug__
    files = sources()
    audit = dict(processes=2,hash_seeds=[0,17],byte_identical=True,sources=files,receipts={})
    for script,output in [("check_short.py","receipt_short.json"),
                          ("check_bank.py","receipt_bank.json"),
                          ("check_prefix.py","receipt_prefix.json"),
                          ("check_square_grid.py","receipt_square_grid.json"),
                          ("check_volume.py","receipt_volume.json"),
                          ("check_ladder.py","receipt_ladder.json")]:
        first=run(0,script)
        print(script,"Pass 1",len(first),flush=True)
        assert first==run(17,script) and files==sources()
        assert json.loads(first)["all_checks_ok"]
        (HERE/output).write_bytes(first)
        audit["receipts"][output]=dict(bytes=len(first),sha256=sha256(first).hexdigest())
        print(script,"Pass 2",audit["receipts"][output],flush=True)
    (HERE/"replay_audit.txt").write_text(json.dumps(audit,sort_keys=True,indent=2)+"\n")
