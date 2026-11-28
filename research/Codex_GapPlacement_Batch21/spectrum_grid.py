from shared import *
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import subprocess

def work(case):
    H,M,shape=case
    name=f'weil_{H}_{M}_{shape}'
    for flag in ([],['--replay']):
        subprocess.run([sys.executable,'-B',str(HERE/'spectral.py'),str(H),str(M),shape,*flag],check=True,cwd=HERE)
    return name

if __name__=='__main__':
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(work,product((27720,360360),(128,192,256),('Fejer','Sonine','Hann','B3'))))

