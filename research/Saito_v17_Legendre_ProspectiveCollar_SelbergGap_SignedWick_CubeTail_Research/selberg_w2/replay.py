"""Regenerate post-seal W2 receipts; forecast replay belongs to the isolated intake stage."""
import hashlib, os, subprocess, sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
def main():
    lines=(ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines()
    assert len(lines)==8
    for line in lines:
        h,p=line.split()
        assert hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h
    env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1','PYTHONDONTWRITEBYTECODE':'1'}
    stages=[['grid_replay.py'],['universe_sizes.py'],['spectral_post.py'],['matrix_controls.py'],['joint.py'],
            ['joint.py','--adaptive','8','128','256','512','32768'],['quadratic_test.py'],
            ['primal_extra/physical.py'],['primal_extra/replay.py'],['primal_extra/transfer.py'],['nested_bounds.py'],
            ['primal_extra/mutation_control.py']]
    if '--grid-already-replayed' in sys.argv:
        assert (ROOT/'receipts/selberg_majorants.json').is_file()
        stages=stages[1:]
    for stage in stages:
        subprocess.run([sys.executable,str(HERE/stage[0]),*stage[1:]],cwd=ROOT,env=env,check=True)
if __name__=='__main__':main()
