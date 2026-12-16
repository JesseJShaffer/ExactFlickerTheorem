"""Re-run all exact tests under two hash seeds and check every seed byte."""
from hashlib import sha256
import os, subprocess, sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
def replay(seed,script,name):
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONHASHSEED=str(seed),
             PYTHONPATH=os.pathsep.join(str(HERE.parent/name) for name in
                    ('SourceTensor','DualWaveSupply','SharedWavePrice','WaveGrid')))
    r=subprocess.run([sys.executable,'-B',script],check=True,cwd=HERE,
                     env=env,stdout=subprocess.PIPE,timeout=480)
    return r.stdout,(HERE/name).read_bytes()
if __name__=='__main__':
    for script,name in [('sweep.py','receipt_sweep.json'),('test_axes.py','receipt_axes.json'),
                        ('joint_scale.py','receipt_joint_scale.json'),
                        ('surface_scale.py','receipt_surface_scale.json'),
                        ('cut_sweep.py','receipt_cut_sweep.json')]:
        first=replay(0,script,name)
        if first!=replay(17,script,name):
            raise RuntimeError(f'replay mismatch {script}')
        print(script,'seeds 0 and 17, byte-identical receipt and stdout.')
        print(first[0].decode(),end='')
    for path in ('sweep.py','test_axes.py','receipt_sweep.json','receipt_axes.json',
                 'joint_scale.py','receipt_joint_scale.json',
                 'surface_scale.py','receipt_surface_scale.json','cut_sweep.py','receipt_cut_sweep.json',
                 '../SharedWavePrice/receipt_cost.json','../WaveGrid/check_wave.py','../WaveGrid/check_tensor.py','../SourceTensor/tensor_probe.py',
                 '../SourceTensor/receipt_tensor.json','../SourceTensor/receipt_contacts.json',
                 '../DualWaveSupply/receipt_supply.json','../../replay.py'):
        print(sha256((HERE/path).read_bytes()).hexdigest(),path)
