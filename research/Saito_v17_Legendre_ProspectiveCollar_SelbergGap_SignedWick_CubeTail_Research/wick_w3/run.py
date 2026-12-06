"""Regenerate W3 extensions in dependency order after the eight forecasts are sealed."""
import subprocess,sys
from pathlib import Path
root=Path(__file__).resolve().parent
if __name__=='__main__':
    for script in ('ladder','chen','independent','chain_check','upgrades','log_check','native_centered','post'):
        subprocess.run([sys.executable,str(root/(script+'.py'))],check=True)
