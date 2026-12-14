"""Private v3.33 checker with all 148 heights/horizons and square-frontier peeling."""
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent/'v3_33_DirectRH_HorizonHalfPlane_Lab'
CHECKER = '77775e20325a823755e71368e9f52fa84b622be1b2d4bcfd10d7c835aeb4b60b'


def check():
    assert __debug__
    assert sha256((SOURCE/'check_rh_horizon_halfplane.py').read_bytes()).hexdigest()==CHECKER
    sys.dont_write_bytecode = True
    sys.path.insert(0,str(SOURCE))
    import check_rh_horizon_halfplane as lab
    assert Path(lab.__file__).resolve()==SOURCE/'check_rh_horizon_halfplane.py'
    # Complete the three height schedules that had previously been clipped.
    schedules = {'t_12500':(1,2,4,9,16),'t_20000':(1,2,4,9),'t_25000':(1,2,4)}
    lab.CHECK_HEIGHT_SPECS = tuple((a,t,schedules.get(a,cs)) for a,t,cs in lab.CHECK_HEIGHT_SPECS)
    # Keep its independent recursive source peel. Remove the entire optional
    # primality shortcut and run the existing square-frontier loop on each residue.
    code = lab.CPP_CHECKER_KERNEL
    code = code[:code.index('static inline uint64_t mulmod_u64')] + code[code.index('static std::pair<bool, int8_t> classify_mmap'):]
    code = code[:code.index('    if (is_prime_')] + code[code.index('    for (size_t i = 16;'):]
    assert 'powmod' not in code and 'is_prime_' not in code
    marker = '    const double sigs[4]'
    assert code.count(marker)==1
    lab.CPP_CHECKER_KERNEL = code.replace(marker,
        '    if (odd_p.empty() || uint64_t(odd_p.back())*odd_p.back() <= 136918368ULL) return 12;\n'+marker)
    base = HERE/'.work'
    base.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=base) as tmp:
        os.environ['TMPDIR'] = tmp
        lab.LAB_DIR = Path(tmp)
        lab.SCRATCH_DIR = Path(tmp)
        lab.CHECKER_RECEIPT_PATH = Path(tmp)/'independent.json'
        ops = lab.CheckerOps()
        data = json.loads(lab.PROBE_RECEIPT_PATH.read_bytes())
        assert lab.count_json_floats(data)==0
        dec = lab.check_decimal68_independent(data,ops)
        grid = lab.run_cpp_independent_checker(data,ops)
        assert grid['horizon_cells_checked']==148 and grid['ok'] and dec['ok'],(grid,dec)
        summary = dict(decimal68=dec,analytic=grid,checker_source=CHECKER,
                       classifier='cardinal spine plus recursive square-frontier peel',
                       private_cpp_sha256=sha256(lab.CPP_CHECKER_KERNEL.encode()).hexdigest())
        assert lab.count_json_floats(summary)==0
        print(json.dumps(summary,sort_keys=True,indent=2))


if __name__=='__main__':
    check()
