"""Verify both source manifests and replay all new Geode receipts."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
SETS=ROOT/'set_tests'

def manifest(base):
    lines=(base/'SHA256SUMS.txt').read_text().splitlines()
    for line in lines:
        digest,relative=line.split('  ',1)
        if sha256((base/relative).read_bytes()).hexdigest()!=digest:
            raise ValueError(f"Checksum mismatch: {relative}")
    print(f"Verified {len(lines)} manifest entries in {base.name}.",flush=True)

def run(path,*args):
    print(f"Replaying {path.relative_to(ROOT)}",flush=True)
    subprocess.run([sys.executable,'-E','-B',str(path),*map(str,args)],cwd=path.parent,check=True)

def main():
    if not __debug__:raise RuntimeError("Enable Python assertions for replay.")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--all',action='store_true',help='Also recompute the underlying set-cardinality release')
    a=p.parse_args()
    manifest(ROOT)
    manifest(SETS)
    if a.all:run(SETS/'verify.py')
    geo=ROOT/'geode'
    run(geo/'faces/check_face_layers.py')
    calls=[
        ('wave/geode_wave.py','wave/wave_receipt.json',['--sets',SETS/'shell']),
        ('wave/square_aggregate.py','wave/square_aggregate.json',['--sets',SETS/'shell']),
        ('native/native_faces.py','native/native_faces.json',['--oracle','--midpoint',2097153,'--midpoint',2097154,'--midpoint',111546646,'--midpoint',111546648]),
        ('native/native_faces.py','native/square_diagonal.json',['--oracle','--midpoint',85,'--owners',1]),
        ('blocks/check_faces.py','blocks/face_receipt.json',['--sets',SETS/'blocks']),
        ('blocks/price_faces.py','blocks/price_receipt.json',['--sets',SETS/'blocks','--faces',geo/'blocks/face_receipt.json']),
        ('blocks/wide_faces.py','blocks/wide_faces_receipt.json',['--sets',SETS/'blocks'])]
    with tempfile.TemporaryDirectory() as temporary:
        for filename,expected,flags in calls:
            output=Path(temporary)/Path(expected).name
            run(geo/filename,*flags,'--output',output)
            if output.read_bytes()!=(geo/expected).read_bytes():
                raise ValueError(f"Changed receipt: {expected}")
    print("All Geode face and pricing receipts passed.",flush=True)
if __name__=='__main__':main()
