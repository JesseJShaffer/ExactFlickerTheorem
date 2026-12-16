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
    scripts = [UP/"replay.py",HERE/"check_wave.py",HERE/"check_tensor.py",HERE/"check_rung.py",
               HERE/"check_pairs.py",HERE/"check_terminal.py",HERE/"check_divisor.py",HERE/"verify_replay.py"]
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


def run(seed,script):
    return subprocess.check_output([sys.executable,"-B",script],cwd=HERE,timeout=420,
        env=dict(os.environ, PYTHONHASHSEED=str(seed)))


if __name__ == "__main__":
    assert __debug__
    files = sources()
    audit = dict(processes=2,hash_seeds=[0,17],byte_identical=True,sources=files,receipts={})
    for tag in ('wave','tensor','rung','pairs','terminal','divisor'):
        script,output=f"check_{tag}.py",f"receipt_{tag}.json"
        first=run(0,script)
        raw=(HERE/output).read_bytes()
        print(script,"Pass 1",len(raw),flush=True)
        assert first==run(17,script) and files==sources()
        assert raw==(HERE/output).read_bytes() and json.loads(raw)["all_checks_ok"]
        audit["receipts"][output]=dict(bytes=len(raw),sha256=sha256(raw).hexdigest(),
                                      stdout_hash=sha256(first).hexdigest())
        print(script,"Pass 2",audit["receipts"][output],flush=True)
    (HERE/"replay_audit.txt").write_text(json.dumps(audit,sort_keys=True,indent=2)+"\n")
