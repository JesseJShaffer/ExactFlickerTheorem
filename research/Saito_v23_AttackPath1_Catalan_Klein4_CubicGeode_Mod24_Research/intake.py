"""Verify the sealed experiment design and the complete companion before any run."""
from hashlib import sha256
from pathlib import Path,PurePosixPath
from zipfile import ZipFile
import re

ROOT=Path(__file__).resolve().parent
PIN='178d6b831d743d2d109f6f201629b5a21d2244f821aaa7a24cac30f2aedabe5e'
BUNDLE='inputs/Saito_v23_Companion_Resources_Bundle.zip'

def digest(v):return sha256(v).hexdigest()

def manifest(data):
    result={}
    for line in data.decode().splitlines():
        m=re.fullmatch(r'([0-9a-f]{64})  (.+)',line)
        if not m:raise ValueError('Invalid checksum line')
        h,name=m.groups()
        if name in result or PurePosixPath(name).is_absolute() or '..' in PurePosixPath(name).parts:
            raise ValueError('Duplicate or unsafe checksum path')
        result[name]=h
    return result

def check(base=ROOT):
    seal=(base/'FORECAST_COMMITMENTS.txt').read_bytes()
    assert digest(seal)==PIN
    members=manifest(seal)
    assert set(members)=={BUNDLE,*('forecasts/W%d.txt'%k for k in range(1,5))}
    for name,h in members.items():assert digest((base/name).read_bytes())==h,name
    with ZipFile(base/BUNDLE) as z:
        names=z.namelist();assert len(names)==len(set(names))
        expected=manifest(z.read('MANIFEST_SHA256.txt'))
        assert len(expected)==25 and set(names)==set(expected)|{'MANIFEST_SHA256.txt'}
        for name,h in expected.items():assert digest(z.read(name))==h,name
    return members[BUNDLE]
