"""Batch-local builds and byte-stable output. The authenticated input cache is read-only."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "Codex_GapPlacement_Batch22"
WORK = HERE / ".work"
WORK.mkdir(exist_ok=True)
SIZE = 4118054812
DIGEST = "0a8ee704afaafcdf993a8bae829524e485e5d61212b48b9cd71c3b3a2f34b3e5"


def build(name):
    exe = WORK / name
    src = HERE / (name + ".cpp")
    with (WORK / (name + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not exe.exists() or exe.stat().st_mtime_ns < max(p.stat().st_mtime_ns for p in (src, HERE/"sources.hpp")):
            subprocess.run(["g++", "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True,
                           env=dict(os.environ, TMPDIR=str(WORK)))
    return exe


def source_path():
    path = OLD / ".work/gaps.u8"
    if not path.exists():
        path = WORK / "gaps.u8"
        with (WORK/"gaps.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            if not path.exists():
                part = path.with_suffix(".part")
                with part.open("wb") as f:
                    subprocess.run([build("make_sources"), "100000000000"], stdout=f, check=True)
                part.replace(path)
    with path.open("rb") as f:
        if path.stat().st_size != SIZE or hashlib.file_digest(f,"sha256").hexdigest() != DIGEST:
            raise ValueError("Incorrect prime source stream")
    return path


def receipt(name, obj):
    content=(json.dumps(obj, separators=(",", ":"), sort_keys=True, allow_nan=False)+"\n").encode()
    path=HERE/(name+".json")
    if "--check" in sys.argv or "--replay" in sys.argv:
        if path.read_bytes()!=content:
            raise ValueError("Receipt mismatch: "+name)
    else:
        part=path.with_suffix(".part")
        part.write_bytes(content)
        part.replace(path)
    print(name, hashlib.sha256(content).hexdigest(), flush=True)
