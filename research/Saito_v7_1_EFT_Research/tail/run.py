"""Rebuild both consecutive-shell and signed-Gram receipts, without prior work files."""
from concurrent.futures import ThreadPoolExecutor
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,json,subprocess
from common import HERE,table,bit_table
import block,gram
def main():
    p=argparse.ArgumentParser();p.add_argument('--output',type=Path,default=HERE);p.add_argument('--workers',type=int,default=3,choices=(1,2,3))
    args=p.parse_args();args.output.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory() as temp:
        dst=Path(temp);tt=table();bt=bit_table();btable=''.join(f'{i}\n' for i in bt);bank=''.join(f'{a} {b}\n' for a,b in tt)
        for engine in ('block','gram'):
            subprocess.run(['c++','-O3','-std=c++17',str(HERE/(engine+'.cpp')),'-o',str(dst/engine)],check=True)
        def job(job):
            e,n,b=job
            def cutoff(k):return isqrt(isqrt(isqrt(k**9)))
            data=f'{n} {cutoff(n)}\n' if e=='gram' else f'{n} {b} {int(e=="dyadic")}\n'+(btable if e=='dyadic' else bank)+''.join(f'{cutoff(k)}\n' for k in range(n,b))
            path=dst/f'{e}_{n}'
            with path.open('w') as f:subprocess.run([str(dst/('block' if e=='dyadic' else e))],input=data,stdout=f,text=True,check=True)
            return path
        bins=[(1000000,1001800),(1001800,1003600),(1003600,1005400)]
        ns=(1000000,1000001,1000455)
        work=[('block',51,52)]+[('block',a,b) for a,b in bins]+[('gram',n,0) for n in ns]+[('dyadic',51,52)]+[('dyadic',a,b) for a,b in bins]
        with ThreadPoolExecutor(args.workers) as pool:paths=list(pool.map(job,work))
        block.small_check(paths[0],tt)
        out=block.assemble(paths[1:4],tt);g=gram.assemble(dict(zip(ns,paths[4:7])))
        block.small_check(paths[7],bt,True);bits=block.assemble(paths[8:],bt,True)
        for name,result in (('block',out),('signed_gram',g),('product',bits)):
            (args.output/(name+'.json')).write_text(json.dumps(result,separators=(',',':'))+'\n')
        print('PASS: all 5400 targets, leave-one-out, nine lanes; all eight signed-Gram comparisons')
if __name__=='__main__':main()
