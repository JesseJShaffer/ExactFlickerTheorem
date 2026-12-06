"""Run the forecast receivers with only their permitted source and proof inputs mounted."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,tempfile
ROOT=Path(__file__).resolve().parent
def inputs(base):
    selected=set()
    for prefix,names in {
        'species_w1':'forecast.py cert.py model.py shared_prices.json',
        'wick_w3':'chain.cpp chain_forecast.py chen_forecast.py common.py forecast.py native_v17.cpp reordered_wick.cpp',
        'selberg_w2':'caps.py dense_gmp.cpp exact.py forecast_shared.py joint_engine.py majorant.py optimize.py priority.py',
        'selberg_w2/primal_extra':'tight.py exact_solve.cpp coefficients.cpp triangular_basis.py lift_vectors.py',
        'wheel_w4':'forecast.py'}.items():
        selected.update(f'{prefix}/{name}' for name in names.split())
    for pat in ('species_w1/forecast_proofs/*.json','species_w1/native/*.py','species_w1/native/*.cpp','selberg_w2/primal_extra/basis_seeds/*_buf1.dat','selberg_w2/primal_extra/verified_vectors/*_buf1.dat','selberg_w2/witness/opt_*.dat','selberg_w2/witness/std_*.dat'):
        selected.update(p.relative_to(base).as_posix() for p in base.glob(pat))
    return sorted(selected)
def commitment(work):
    rows=[]
    for i in range(1,9):
        p=work/'forecasts'/f'F{i}.json';b=p.read_bytes()
        assert json.loads(b)['target_label_queries']==0
        rows.append(hashlib.sha256(b).hexdigest()+'  '+p.relative_to(work).as_posix())
    return '\n'.join(rows)+'\n'
def run(work):
    with tempfile.TemporaryDirectory(prefix='source_only18_') as td:
        room=Path(td)
        for f in inputs(ROOT):
            dest=room/f;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/f,dest)
        for f in ('forecasts','receipts','selberg_w2/primal_extra/bounds'):(room/f).mkdir(parents=True,exist_ok=True)
        (room/'sitecustomize.py').write_text("from pathlib import Path\nassert not Path('/workspace').exists() and not Path('/mnt/data').exists() and not Path('/room/intake').exists() and not Path('/room/selberg_w2/post').exists()\n")
        cmd=['bwrap','--unshare-pid']
        for f in ('/usr','/bin','/lib','/lib64','/etc'):cmd+=['--ro-bind',f,f]
        for prefix in sorted({sys.prefix,sys.base_prefix}):
            if not (prefix=='/usr' or prefix.startswith('/usr/')):cmd+=['--ro-bind',prefix,prefix]
        cmd+=['--proc','/proc','--dev','/dev','--tmpfs','/tmp','--bind',str(room),'/room','--chdir','/room']
        for k,v in dict(PYTHONPATH='/room',HOME='/room',TMPDIR='/tmp',PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1').items():cmd+=['--setenv',k,v]
        def lane(stages):
            for s in stages:
                subprocess.run(cmd+[sys.executable,'-B',s],check=True,stdout=subprocess.DEVNULL)
        with ThreadPoolExecutor(4) as e:
            jobs=[e.submit(lane,L) for L in (
                ['species_w1/forecast.py'],['selberg_w2/priority.py','selberg_w2/forecast_shared.py'],
                ['wick_w3/forecast.py','wick_w3/chain_forecast.py','wick_w3/chen_forecast.py'],['wheel_w4/forecast.py'])]
            for j in jobs:j.result()
        seal=commitment(room)
        assert seal==(ROOT/'FORECAST_COMMITMENTS.txt').read_text(),'prospective hashes differ'
        for pref in ('forecasts','receipts','selberg_w2/primal_extra/bounds'):
            for p in (room/pref).glob('*.json'):
                dest=work/p.relative_to(room);dest.parent.mkdir(exist_ok=True,parents=True)
                shutil.copyfile(p,dest)
        (work/'FORECAST_COMMITMENTS.txt').write_text(seal)
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as td:
        run(Path(td));print('Eight forecast digests reproduced in the source-only room.')
