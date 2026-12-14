"""Replay the pinned v3.33 analytic producer in a private work directory."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import sys

HOME = Path(__file__).resolve().parent
SOURCE = HOME.parent / 'v3_33_DirectRH_HorizonHalfPlane_Lab'
PROBE = 'a8985186734563f10f54bd973943f92916f566b7375a3f10bf702c0c7c695ceb'
EXPECTED = 'b9d74f1309f24c05de4996b393b0cc2380332a243c2423861ec7ff6a789fd208'
RECEIPT = 'receipt_rh_horizon_halfplane.json'


def rerun():
    assert __debug__
    assert sha256((SOURCE/'probe_rh_horizon_halfplane.py').read_bytes()).hexdigest()==PROBE
    original = (SOURCE/RECEIPT).read_bytes()
    assert sha256(original).hexdigest()==EXPECTED
    base = HOME/'.work'
    base.mkdir(exist_ok=True)
    sys.dont_write_bytecode = True
    sys.path.insert(0,str(SOURCE))
    import probe_rh_horizon_halfplane as lab
    assert Path(lab.__file__).resolve()==SOURCE/'probe_rh_horizon_halfplane.py'
    with TemporaryDirectory(dir=base) as tmp:
        os.environ['TMPDIR'] = tmp
        lab.LAB_DIR = Path(tmp)
        lab.SCRATCH_DIR = Path(tmp)
        lab.RECEIPT_PATH = Path(tmp)/RECEIPT
        assert lab.main()==0
        rebuilt = lab.RECEIPT_PATH.read_bytes()
        if original!=rebuilt:
            (base/'different_grid.json').write_bytes(rebuilt)
            raise ValueError('Changed v3.33 grid '+sha256(rebuilt).hexdigest())
        print('All original grid fields match',len(rebuilt),EXPECTED,flush=True)


if __name__=='__main__':
    rerun()
