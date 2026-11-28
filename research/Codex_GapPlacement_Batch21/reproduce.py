"""Execute each producer and its independent-process byte replay inside Batch 21."""
from pathlib import Path
import os
import subprocess
import sys

HERE=Path(__file__).resolve().parent
# Dependency order is significant for the independent receivers.
JOBS=[('gold21','gold'),('shield21','shield'),('matched21','matched21'),('legendre21','legendre'),
      ('cofactor21','cofactor'),('whole21','whole'),('child_audit','child'),('twins21','twins'),('twin_mass21','twin_mass21'),
      ('order4','order4'),('transport21','transport'),('mellin21','mellin'),('fidelity21','fidelity'),
      ('spectrum_grid','spectral'),('mp_spectrum','mp'),('signed21','signed')]
def run():
    env=dict(os.environ,TMPDIR=str(HERE),PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1')
    for script,log in JOBS:
        with (HERE/(log+'_run.log')).open('w') as f:
            for extra in ([[]] if script=='spectrum_grid' else [[],['--replay']]):
                subprocess.run([sys.executable,'-B',script+'.py',*extra],cwd=HERE,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
            if script=='order4':
                subprocess.run([sys.executable,'-I','-B','verify_order4.py','order4.json'],cwd=HERE,env=env,stdout=f,check=True)
    for cmd in (['ledger21.py'],['ledger21.py','--replay'],['audit21.py'],['audit21.py','--replay']):
        subprocess.run([sys.executable,'-B',*cmd],cwd=HERE,env=env,check=True)
if __name__=='__main__':run()

