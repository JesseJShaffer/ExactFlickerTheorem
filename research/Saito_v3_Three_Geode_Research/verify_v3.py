"""Check package custody and rebuild the four research receipts and the spectral supplement."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

BASE = Path(__file__).resolve().parent
SCRIPTS = ('shell/pair_shell.py','shell/reset_spectrum.py','twist/twist.py',
           'blocks/block_floor.py','donors/donors.py','coupler/residue_symmetry.py',
           'coupler/prime_shell.py','coupler/dyadic_margin.py','coupler/coupler.py',
           'coupler/three_way.py')


def check_manifest():
    manifest=BASE/'SHA256SUMS.txt'
    declared={}
    for line in manifest.read_text().splitlines():
        digest,name=line.split('  ',1)
        if name in declared or Path(name).is_absolute() or '..' in Path(name).parts:
            raise ValueError(f'Invalid manifest path: {name}')
        declared[name]=digest
    physical={p.relative_to(BASE).as_posix() for p in BASE.rglob('*')
              if p.is_file() and p!=manifest and '__pycache__' not in p.parts}
    if physical!=set(declared):
        raise ValueError(f'Manifest inventory difference: {physical ^ set(declared)}')
    for name,digest in declared.items():
        if sha256((BASE/name).read_bytes()).hexdigest()!=digest:
            raise ValueError(f'Changed file: {name}')
    print(f'{len(declared)} manifest entries verified.',flush=True)


def replay(name):
    result=subprocess.run([sys.executable,'-B',str(BASE/name)],cwd=BASE,check=True,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    return result.stdout.strip()


if __name__=='__main__':
    check_manifest()
    # Two independent replays can share the machine without a high peak memory requirement.
    with ThreadPoolExecutor(max_workers=2) as pool:
        for name,result in zip(SCRIPTS,pool.map(replay,SCRIPTS)):
            print(f'{name}: {result}',flush=True)
    print('PASS: all v3 receipts regenerated.')
