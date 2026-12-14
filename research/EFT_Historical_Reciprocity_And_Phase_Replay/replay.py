#!/usr/bin/env python3
"""Rebuild the four deterministic receipts in an isolated directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copy2
from subprocess import run
from time import perf_counter
import hashlib, sys
root = Path(__file__).resolve().parent
names = ('RESULTS.json','FACES.json','ANCHOR_FORECAST.json','ANCHOR.json')
with TemporaryDirectory(prefix='eft-historical-') as tmp:
    dest = Path(tmp)
    for script in ('run.py','faces.py','anchor.py'):
        copy2(root/script,dest/script)
    start = perf_counter()
    for script in ('run.py','faces.py','anchor.py'):
        run([sys.executable,script],cwd=dest,check=True,capture_output=True)
    for name in names:
        data=(dest/name).read_bytes()
        assert data==(root/name).read_bytes(),name
        print(name,hashlib.sha256(data).hexdigest(),'BYTE_IDENTICAL')
    print(f'Elapsed: {perf_counter()-start:.3f} s')
