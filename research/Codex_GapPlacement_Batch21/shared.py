"""Batch-local outputs and read-only historical arithmetic."""
import hashlib
import json
import math
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
B20 = HERE.parent / 'Codex_GapPlacement_Batch20'
sys.dont_write_bytecode = True
sys.path.insert(0, str(B20))
import common20

common20.history.D = common20.history.base.D = HERE
os.environ.update(TMPDIR=str(HERE), OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='2')
if not __debug__:
    raise RuntimeError("Assertions are required")

def read(path):
    return json.loads(path.read_bytes())

def emit(name, data):
    target = HERE / (name + '.json')
    payload = (json.dumps(data, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()
    if '--replay' in sys.argv:
        if target.read_bytes() != payload:
            raise AssertionError('Replay mismatch: ' + name)
    else:
        tmp = target.with_suffix('.part')
        tmp.write_bytes(payload)
        tmp.replace(target)
    print(name, hashlib.sha256(payload).hexdigest(), flush=True)

def grid(n, A, d):
    t, r = divmod(n,A)
    u, rem = divmod(n,d)
    assert A*t+r == d*u+rem and 0 <= r < A and 0 <= rem < d
    return [t,r,u,rem]

