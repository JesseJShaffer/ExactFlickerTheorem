"""Re-run the original survey twice and save reproducible rational inputs for the formal checks."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
from tempfile import TemporaryDirectory
import json
import sys
import subprocess

HOME = Path(__file__).resolve().parent
LAB = HOME.parent / 'v3_38A_GRH_Boxes_Weil_Survey1_Lab'
PIN = 'cc286802246e03898809bbfd7b960b42135bc948d99c18adfad5c51701512300'
SOURCE = LAB / 'probe_grh_boxes_weil_survey1.py'
CHECK = LAB / 'check_grh_boxes_weil_survey1.py'
DATA = LAB / 'receipt_grh_boxes_weil_survey1.json'
SCALE = int("1"+"0"*24)


def no_float(s):
    raise ValueError(s)


def load(p):
    return json.loads(p.read_bytes(), parse_float=no_float, parse_constant=no_float)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def extract(path):
    sys.path.insert(0,str(LAB))
    import probe_grh_boxes_weil_survey1 as lab
    lab.RECEIPT_PATH = path / DATA.name
    grams = {}
    polynomials, controls = [], []
    gram = lab.WeilPrimorialGrid.build_gram_tables
    normalize = lab.normalize_jensen_from_ratios_dec

    def record_grid(self,bank,size,s,t):
        result = gram(self,bank,size,s,t)
        if s == 1000000000 and t == 10000000:
            for kind, raw, arch, pole, _ in result[2]:
                grams[f'{self.H}/{size}/{kind}'] = dict(raw=raw, pole=pole, arch=arch)
        return result

    def save(poly):
        return [round(Fraction(c)*SCALE) for c in poly]

    def record_poly(*args,**kwargs):
        answer = normalize(*args,**kwargs)
        frame = sys._getframe(1)
        data = frame.f_locals
        if frame.f_code.co_name == 'run_probe1':
            polynomials.append([data['kern'],data['d'],data['n'],save(answer[2])])
        if frame.f_code.co_name == 'run_probe4':
            controls.append([data['kern'],data['d'],data['n0'],save(answer[0]),save(answer[2])])
        return answer

    lab.WeilPrimorialGrid.build_gram_tables = record_grid
    lab.normalize_jensen_from_ratios_dec = record_poly
    lab.main()
    assert lab.RECEIPT_PATH.read_bytes() == DATA.read_bytes()
    rows = load(DATA)['probe1_analytic_moment_transfer']['grid_measurements']
    assert [r[:3] for r in polynomials] == [[i['kernel'],i['d'],i['n']] for i in rows]
    assert len(grams) == 60 and len(controls) == 18 and len(polynomials) == 186
    extra = []
    for d in (7,9,11):
        for kind in ('xi','chi4','chi12'):
            for n in (0,1,d,d*d,d*d*d//4,d*d*d,2*d*d*d,4*d*d*d):
                ratios,_ = lab.gamma_block_dec(kind,n,d,n_pts=180,prec=90)
                extra.append([kind,d,n,save(normalize(ratios,d,prec=85)[2])])
    obj = dict(source=PIN, scale=SCALE, matrices=grams, grid=polynomials, extra=extra, unshifted=controls)
    (path/'inputs.json').write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')


def main():
    assert __debug__ and digest(DATA)==PIN
    assert digest(SOURCE)=='594f7ea493d4ef0e75fe250077c219ba6c57785c0dad2aefa8cdb2bbd3461320'
    assert digest(CHECK)=='53e2835b94623e03537681161458117cf8f7eb1228c50b4e80d6d3863328f092'
    work=HOME/'.work'
    work.mkdir(exist_ok=True)
    if len(sys.argv)>1:
        path = Path.cwd()
        assert path.parent == work and sys.argv[1]=='extract'
        extract(path)
        return
    previous=None
    for i in (1,2):
        with TemporaryDirectory(dir=work) as tmp:
            subprocess.run([sys.executable,'-B',Path(__file__).resolve(),'extract'],cwd=tmp,check=True)
            src=Path(tmp)/'inputs.json'
            print('Input reconstruction',i,digest(src),flush=True)
            if previous is not None:
                assert previous == src.read_bytes()
            previous=src.read_bytes()
    subprocess.run([sys.executable,'-B',CHECK],cwd=work,check=True)
    (HOME/'inputs.json').write_bytes(previous)
    print('Input and survey replays identical',flush=True)


if __name__ == '__main__':
    main()
