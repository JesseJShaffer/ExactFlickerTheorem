"""Reproduce the three T4 receipts; --write is explicit reconstruction mode."""
from pathlib import Path
import subprocess,sys

HERE=Path(__file__).resolve().parent
OUTPUTS=('cubic_receipt.json','spectral_receipt.json','analytic_receipt.json')
if __name__=='__main__':
    for script in ('cubic.py','spectral_scaling.py','analytic.py'):
        args=[sys.executable,'-B',str(HERE/script)]
        if '--write' in sys.argv:args.append('--write')
        subprocess.run(args,check=True)
    from checks import validate
    print(validate())
