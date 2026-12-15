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
TURN = UP / "ReciprocalTurnover"


def sources():
    scripts = [UP/"replay.py", TURN/"placed_replay.py", TURN/"energy_replay.py",
               TURN/"projected_replay.py", HERE/"check_lag.py", HERE/"lag_replay.py",
               HERE/"verify_replay.py"]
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
    return hashes


def run(seed):
    return subprocess.check_output([sys.executable,"-B","check_lag.py"],cwd=HERE,timeout=300,
        env=dict(os.environ, PYTHONHASHSEED=str(seed)))


if __name__ == "__main__":
    assert __debug__
    files = sources()
    first = run(0)
    print("Pass 1",len(first),flush=True)
    assert first == run(17) and files == sources()
    assert json.loads(first)["all_checks_ok"]
    (HERE/"receipt_lag.json").write_bytes(first)
    audit = dict(processes=2,hash_seeds=[0,17],byte_identical=True,bytes=len(first),
                 sha256=sha256(first).hexdigest(),sources=files)
    (HERE/"replay_audit.txt").write_text(json.dumps(audit,sort_keys=True,indent=2)+"\n")
    print("Pass 2",audit["sha256"],flush=True)
