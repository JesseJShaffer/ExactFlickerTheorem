"""Batch-local reproducible paths, builds and receipt writing."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import fcntl
from functools import lru_cache

HOME_DIR = Path(__file__).resolve().parent
WORK = HOME_DIR / '.work'
WORK.mkdir(exist_ok=True)
PREVIOUS = HOME_DIR.parent / 'Codex_GapPlacement_Batch21'

def build(name):
    binary = WORK / name
    deps = [HOME_DIR / (name+'.cpp'), HOME_DIR/'sources22.hpp']
    with (WORK/(name+'.lock')).open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        if not binary.exists() or binary.stat().st_mtime_ns < max(x.stat().st_mtime_ns for x in deps):
            subprocess.run(['g++','-O3','-std=c++17',str(deps[0]),'-o',str(binary)],check=True,
                           env=dict(os.environ,TMPDIR=str(WORK)))
    return binary

SOURCE_SIZE = 4118054812
SOURCE_SHA256 = "0a8ee704afaafcdf993a8bae829524e485e5d61212b48b9cd71c3b3a2f34b3e5"

@lru_cache(maxsize=1)
def sources():
    target = WORK/'gaps.u8'
    with (WORK/'sources.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        if not target.exists():
            exe=build('sources22')
            temp=WORK/'gaps.part'
            with temp.open('wb') as f:
                subprocess.run([str(exe),'100000000000'],stdout=f,check=True)
            temp.replace(target)
        with target.open('rb') as stream:
            if (target.stat().st_size != SOURCE_SIZE or
                    hashlib.file_digest(stream, 'sha256').hexdigest() != SOURCE_SHA256):
                raise ValueError('Source gap stream failed its byte certificate')
    return target

def receipt(name, obj):
    blob=(json.dumps(obj,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
    dest=HOME_DIR/(name+'.json')
    if '--replay' in sys.argv:
        if dest.read_bytes()!=blob:raise ValueError('Byte replay differed: '+name)
    else:
        part=dest.with_suffix('.part')
        part.write_bytes(blob);part.replace(dest)
    print(name,hashlib.sha256(blob).hexdigest(),flush=True)
