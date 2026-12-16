"""Recompute the signed and unsigned comparisons with two hash seeds."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
def replay(seed):
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONHASHSEED=str(seed))
    r=subprocess.run([sys.executable,'-B','tensor_probe.py'],check=True,cwd=HERE,
                     env=env,stdout=subprocess.PIPE,timeout=600)
    return r.stdout,(HERE/'receipt_tensor.json').read_bytes()

if __name__=='__main__':
    first=replay(0)
    print('Seed 0 complete',flush=True)
    second=replay(17)
    if first!=second:
        raise RuntimeError('non-reproducible replay')
    print('Seed 17 complete. Byte-identical receipt and stdout.')
    print(first[0].decode(),end='')
    for path in ('tensor_probe.py','receipt_tensor.json','../WaveGrid/check_wave.py',
                 '../WaveGrid/check_tensor.py','../SharedWavePrice/receipt_cost.json','../DualWaveSupply/receipt_supply.json','../../replay.py'):
        print(sha256((HERE/path).read_bytes()).hexdigest(),path)
    def cuts(seed):
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONHASHSEED=str(seed))
        r=subprocess.run([sys.executable,'-B','check_cuts.py'],check=True,cwd=HERE,
                         env=env,stdout=subprocess.PIPE,timeout=60)
        return r.stdout,(HERE/'receipt_cuts.json').read_bytes()
    third=cuts(0)
    if third!=cuts(17):
        raise RuntimeError('non-reproducible alternative cuts')
    print('Byte-identical alternative cuts and stdout.')
    print(third[0].decode(),end='')
    for path in ('check_cuts.py','receipt_cuts.json'):
        print(sha256((HERE/path).read_bytes()).hexdigest(),path)
    def contacts(seed):
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONHASHSEED=str(seed))
        r=subprocess.run([sys.executable,'-B','check_contacts.py'],check=True,cwd=HERE,
                         env=env,stdout=subprocess.PIPE,timeout=300)
        return r.stdout,(HERE/'receipt_contacts.json').read_bytes()
    last=contacts(0)
    if last!=contacts(17):
        raise RuntimeError('non-reproducible contact counts')
    print('Byte-identical contact counts and stdout.')
    print(last[0].decode(),end='')
    for path in ('check_contacts.py','receipt_contacts.json'):
        print(sha256((HERE/path).read_bytes()).hexdigest(),path)
