"""Rebuild all W3 controls after the external eight-forecast seal."""
from common import *
from concurrent.futures import ThreadPoolExecutor
import sys
def main():
    lines=(ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines()
    assert len(lines)==8
    for line in lines:
        h,path=line.split();assert sha256((ROOT/path).read_bytes()).hexdigest()==h
    def run(name):
        subprocess.run([sys.executable,'-B',str(HERE/name)],cwd=ROOT,check=True)
    if not (ROOT/'receipts/wick_chen_certificates.json').is_file():run('chen_forecast.py')
    with ThreadPoolExecutor(3) as pool:
        jobs=[pool.submit(run,s)for s in ('independent.py','stretch.py','check_chen.py')]
        run('post.py')
        for j in jobs:j.result()
    for line in lines:
        h,path=line.split();assert sha256((ROOT/path).read_bytes()).hexdigest()==h
if __name__=='__main__':main()
