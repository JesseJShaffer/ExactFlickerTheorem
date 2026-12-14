"""Rebuild the pinned v3.36B producer twice in private directories and run its independent check."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SURVEY = HERE.parent/'v3_36B_Legendre_Shield_Survey2_Lab'
PROBE = 'probe_leg_shield_survey2.py'
ENGINE = 'shield_survey2_engine.cpp'
CHECK = 'check_leg_shield_survey2.py'
DATA = 'receipt_leg_shield_survey2.json'
PINS = {
    PROBE: 'a0b7eb3f8071072075c810d1ba314c688c6746417f44d205afbf48d8efed2c0d',
    ENGINE: '402b9636c0c432d18b1bdb8b3e2fffc4b2f3430344cdf00ca9dcbad7b85086bb',
    CHECK: '35d4ee4cc12e6b1bbd730c2f836b08b12330507ab6900d650864bdb68beed269',
    DATA: '043ab6da331ce5a4e752ec6c6c91ea1e08ab22f5bea838726fc332cac856f185',
}


def reject(x):
    raise ValueError(x)


def main():
    assert __debug__
    for file, expected in PINS.items():
        assert sha256((SURVEY/file).read_bytes()).hexdigest() == expected
    original = (SURVEY/DATA).read_bytes()
    assert json.loads(original, parse_float=reject, parse_constant=reject)['all_checks_ok']
    private = HERE/'.work'
    private.mkdir(exist_ok=True)
    for i in (1, 2):
        with TemporaryDirectory(dir=private) as folder:
            dest = Path(folder)
            for f in (PROBE, ENGINE):
                shutil.copyfile(SURVEY/f, dest/f)
            env = dict(os.environ, TMPDIR=folder, PYTHONDONTWRITEBYTECODE='1')
            subprocess.run([sys.executable, '-B', PROBE], cwd=dest, check=True,
                           stdout=subprocess.PIPE, env=env)
            blob = (dest/DATA).read_bytes()
            assert blob == original
            print(f'Run {i} byte-identical {len(blob)} {sha256(blob).hexdigest()}', flush=True)
    with TemporaryDirectory(dir=private) as folder:
        env = dict(os.environ, TMPDIR=folder, PYTHONDONTWRITEBYTECODE='1')
        subprocess.run([sys.executable, '-B', SURVEY/CHECK], cwd=folder, check=True, env=env)


if __name__ == '__main__':
    main()
