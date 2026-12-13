"""Rebuild pinned Survey 1 twice. Redirect only its temporary build and output paths."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LAB = HERE.parent / 'v3_37A_TwinPrimes_OneStep_Survey1_Lab'
PIN = '99f7f311da901b107ea5309a8eea4241fdaab9a5d2a4dda3ad42eb05fa70ffa9'
DATA = LAB / 'receipt_tp_onestep_survey1.json'
RUN = """import sys
from pathlib import Path
sys.path.insert(0, sys.argv.pop())
import probe_tp_onestep_survey1 as lab
lab.HERE = Path.cwd()
lab.DEFAULT_OUT = Path.cwd()/lab.DEFAULT_OUT.name
lab.main()
"""


def reject(x):
    raise ValueError(x)


def main():
    assert __debug__
    raw = DATA.read_bytes()
    assert sha256(raw).hexdigest() == PIN
    p = json.loads(raw, parse_float=reject, parse_constant=reject)
    assert p['all_checks_ok']
    for name, digest in [('probe_tp_onestep_survey1.py',
                          'fb923f79b70e3e83099134aa18dfd564261a0227ee541d5abae01143e0d782ca'),
                         ('check_tp_onestep_survey1.py',
                          '08d9fb96950ba8de00f37030aa6bc0a147c94093764a8fa5ddf34cac7b904b32')]:
        assert sha256((LAB / name).read_bytes()).hexdigest() == digest
    for k in ['cpp_engine','inductive_fq','wake_bitmap','v334_transfer']:
        src = Path(p['inputs'][k+('_source' if k == 'cpp_engine' else '_receipt')])
        assert sha256(src.read_bytes()).hexdigest() == p['inputs'][k+'_sha256']
    temp = HERE / '.work'
    temp.mkdir(exist_ok=True)
    for i in [1,2]:
        with TemporaryDirectory(dir=temp) as work:
            env = dict(os.environ, TMPDIR=work, PYTHONDONTWRITEBYTECODE='1')
            subprocess.run([sys.executable, '-B', '-c', RUN, LAB], cwd=work,
                           env=env, check=True, stdout=subprocess.PIPE)
            result = (Path(work) / DATA.name).read_bytes()
            assert result == raw
            print(f'Survey run {i} byte-identical {len(raw)} bytes {PIN}', flush=True)
    with TemporaryDirectory(dir=temp) as work:
        subprocess.run([sys.executable, '-B', LAB/'check_tp_onestep_survey1.py'], cwd=work,
                       check=True, env=dict(os.environ, TMPDIR=work, PYTHONDONTWRITEBYTECODE='1'))


if __name__ == '__main__':
    main()
