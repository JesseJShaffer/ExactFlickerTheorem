"""Recompute the signed and unsigned comparisons with two hash seeds."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
def replay(seed):
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONHASHSEED=str(seed))
    r=subprocess.run([sys.executable,'-B','supply_probe.py'],check=True,cwd=HERE,
                     env=env,stdout=subprocess.PIPE,timeout=600)
    return r.stdout,(HERE/'receipt_supply.json').read_bytes()

if __name__=='__main__':
    first=replay(0)
    print('Seed 0 complete',flush=True)
    second=replay(17)
    if first!=second:
        raise RuntimeError('non-reproducible replay')
    print('Seed 17 complete. Byte-identical receipt and stdout.')
    print(first[0].decode(),end='')
    for path in ('supply_probe.py','receipt_supply.json','../WaveGrid/check_wave.py',
                 '../WaveGrid/check_tensor.py','../SharedWavePrice/receipt_cost.json','../../replay.py'):
        print(sha256((HERE/path).read_bytes()).hexdigest(),path)
