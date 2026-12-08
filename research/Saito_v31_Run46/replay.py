from pathlib import Path
import hashlib,subprocess,sys
root=Path(__file__).resolve().parent
assert hashlib.sha256((root/'PLAN.json').read_bytes()).hexdigest()==(root/'FORECAST_COMMITMENTS.txt').read_text().split()[0]
for name in ('geode31','bilateral31','strip31','spectral31','erh31','audit31'):
    subprocess.run([sys.executable,'-B',str(root/(name+'.py'))],cwd=root,check=True)
