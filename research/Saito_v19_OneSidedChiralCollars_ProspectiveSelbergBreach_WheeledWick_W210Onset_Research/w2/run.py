"""Sterile F2/F3/F4 entry point; all outputs are regenerated from exact proof inputs."""
import argparse,os,sys,tempfile,subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
HERE=Path(__file__).resolve().parent
def run():
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=2);op=ap.parse_args()
    env=os.environ.copy();env.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
    with tempfile.TemporaryDirectory() as root:
        def call(part,cells=()):
            cmd=[sys.executable,'-B',str(HERE/'forecast.py'),'--parts',root,'--part',part]
            if cells:cmd+=['--cells',*map(str,cells)]
            subprocess.run(cmd,check=True,env=env)
        groups=[('G',(32768,)),('F2',(128,256,512,1024,2048,4096,8192,16384,32768)),
                ('G',(16384,)),('G',(8192,)),('G',(128,256,512,1024,2048,4096))]
        with ThreadPoolExecutor(max_workers=op.jobs)as pool:
            pending=[pool.submit(call,*q)for q in groups]
            for future in pending:future.result()
        call('gather')
if __name__=='__main__':run()
