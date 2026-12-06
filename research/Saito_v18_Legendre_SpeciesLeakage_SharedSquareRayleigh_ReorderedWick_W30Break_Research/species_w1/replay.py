"""Run the source-bounded stages and then the guarded post-opening controls."""
import subprocess,os,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
if __name__=='__main__':
    from atlas import seal
    seal()
    for path in ('prospective.py','algebra.py','atlas.py','flows.py','critical.py','cross_forecast.py'):
        subprocess.run([sys.executable,'-B',str(HERE/path)],check=True,
                       env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'})
