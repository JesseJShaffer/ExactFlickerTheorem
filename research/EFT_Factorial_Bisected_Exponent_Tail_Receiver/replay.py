"""Run all research checks from source, deterministic JSON products."""
import subprocess,sys
from pathlib import Path
root=Path(__file__).resolve().parent
for s in ('receiver.py','followup.py','korial_probe.py','anchor_lock.py'):
    subprocess.run([sys.executable,'-B',str(root/s)],cwd=root,check=True)
