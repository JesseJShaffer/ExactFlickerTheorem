"""Rebuild W2 comparison and artifact receipts after the eight-forecast seal."""
from pathlib import Path
import os,subprocess,sys
p=Path(__file__).resolve().parent
env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
for script in [p/'minimax.py',p/'physical_sign.py',p/'log_artifact.py',p/'preflight_check.py',p/'global_safe.py',p/'separation.py',p/'standard_compare.py',p/'endpoint.py',p/'saddle.py',p/'safe_saddle.py',p/'cone_audit.py',p.parent/'uniform.py',p/'minorant_saddle.py',p.parent/'mutations.py']:
    subprocess.run([sys.executable,'-B',str(script)],env=env,check=True)
