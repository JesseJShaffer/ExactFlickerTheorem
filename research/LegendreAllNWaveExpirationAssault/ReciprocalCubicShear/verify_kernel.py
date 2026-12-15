"""Use the sealed checker without changing its lab or reading local proof objects."""
from pathlib import Path
import importlib.util
import sys

HERE = Path(__file__).resolve().parent
ANALYTIC = set()
sys.dont_write_bytecode = True

def kernel():
    source = HERE.parent/'ReciprocalBands/verify_kernel.py'
    from hashlib import sha256
    assert sha256(source.read_bytes()).hexdigest() == "30b3e2fbbeb7978b27924b6610feafdf912e8516d95e9e2c1db29e1afaa11a8c"
    spec = importlib.util.spec_from_file_location("sealed_checker", source)
    check = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(check)
    check.HERE=HERE
    check.NAMES = tuple(sorted(f.stem for f in HERE.glob("*.lean")))
    check.ANALYTIC=ANALYTIC
    check.SCRATCH=HERE/'.work'
    check.SCRATCH.mkdir(exist_ok=True)
    check.ENV["TMPDIR"]=str(check.SCRATCH)
    check.ENV["LEAN_NUM_THREADS"]="2"
    assert check.sealed_sources()=={}
    for m in check.NAMES:
        s=(HERE/(m+'.lean')).read_text()
        assert 'ℝ' not in s and 'ℂ' not in s and len(s.splitlines())<220
        for imp in check.re.findall(r"(?m)^(?:public )?import ([\w.]+)",s):
            assert imp in check.NAMES or '.' in imp
    return check


if __name__=='__main__':
    assert __debug__
    v=kernel()
    v.custody(False)
    log=v.verify()
    log[0]='v3.60 reciprocal cubic shear on top of sealed P4-LEG-V358B'
    v.custody(True)
    (HERE/'kernel_audit.txt').write_text('\n'.join(log)+'\n')
