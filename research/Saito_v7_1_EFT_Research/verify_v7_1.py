"""Replay the sealed mission without changing any delivered artifact."""
import hashlib
import os
from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
ROOT=Path(__file__).resolve().parent
ENV=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
def manifest_check():
    m=ROOT/'SHA256SUMS.txt'
    entries=[line.split('  ',1) for line in m.read_text().splitlines()]
    need={name:h for h,name in entries}
    assert len(need)==len(entries)
    got={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest()
         for p in ROOT.rglob('*') if p.is_file() and p!=m and '__pycache__' not in p.parts}
    if need!=got:raise ValueError('File membership or content mismatch')
    return len(got)
def lane(folder):
    def run(path,args=()):
        z=subprocess.run([sys.executable,'-B',str(path),*args],env=ENV,capture_output=True,text=True)
        if z.returncode:
            raise RuntimeError(folder+' replay failed\n'+z.stdout+'\n'+z.stderr)
    def match(a,b):
        if a.read_bytes()!=b.read_bytes():raise ValueError(f'{a.name} did not reproduce byte for byte')
    src=ROOT/folder
    with TemporaryDirectory() as tmp:
        t=Path(tmp)
        if folder=='entire':
            shutil.copytree(src,t/'entire',ignore=shutil.ignore_patterns('__pycache__','*.json'))
            run(t/'entire'/'run.py')
            for f in ('low_zeros.json','spectra.json'):match(t/'entire'/f,src/f)
            # The pole arithmetic consumes the very same independently rerun zero list.
            run(ROOT/'pole'/'run.py')
            return '42 full entire-L forms and continuous sector tests; 203 brackets; explicit-pole credits.'
        if folder=='step2':
            dest=t/'receipt.json';run(src/'run.py',['--output',str(dest)]);match(dest,src/'receipt.json')
            run(src/'check_adjacent.py')
            return 'Six 19# frames, five adjacent joins, small independent factor and pair-tail oracles.'
        if folder=='tail':
            run(src/'run.py',['--output',str(t)])
            for f in ('product.json','block.json','signed_gram.json'):match(t/f,src/f)
            return '5,400 contiguous shells, leave-one-out, 9 physical lanes, 8 signed Gram comparisons.'
        if folder=='orientation':
            run(src/'run.py');run(src/'check_small.py')
            return 'Seven complete physical triangles and direct independent D=163 cell enumeration.'
        if folder=='density':
            run(src/'run.py')
            run(src/'paired_price.py')
            return 'Both block widths, all 3 pin partitions, both richness levels and paired coset prices.'
        raise ValueError(folder)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use normal assertion-enabled Python')
    print(f'Checked {manifest_check()} SHA-256 entries.',flush=True)
    order=('entire','step2','orientation','density','tail')
    with ThreadPoolExecutor(max_workers=len(order)) as pool:
        jobs={pool.submit(lane,s):s for s in order}
        for f in as_completed(jobs):print('PASS',jobs[f],f.result(),flush=True)
    print(f'PASS all receipts; {manifest_check()} sealed files rechecked after replay.',flush=True)
