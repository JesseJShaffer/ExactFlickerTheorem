import csv
import io
import json
from concurrent.futures import ThreadPoolExecutor
from math import gcd,isqrt
from pathlib import Path
import subprocess
import tempfile
import sys
HERE=Path(__file__).resolve().parent; ROOT=HERE.parent
sys.path.insert(0,str(ROOT))
from forecast_room import commitment
from packing import primes,write
HEADER='N,W,q90,composites,strict_tail,strict_bad,first_bad,cubes,upper_bad'
SAMPLES=(4096,8192,16384,32768,65536,100000,131072,145000,150000,200000,262144)
def factors(m):
    out=[]
    for p in primes(isqrt(m)+1):
        while m%p==0:out.append(p);m//=p
        if p*p>m:break
    if m>1:out.append(m)
    return out
def run():
    assert commitment(ROOT)==(ROOT/'FORECAST_COMMITMENTS.txt').read_text()
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'dense'
        subprocess.run(['g++','-O3','-std=c++17',str(HERE/'dense.cpp'),'-o',str(exe)],check=True)
        tasks=[(32,4096,2)]+[(n,min(n+4999,150000),6) for n in range(32,150001,5000)]+[(n,n,30) for n in SAMPLES]
        def part(t):return subprocess.check_output([str(exe),*map(str,t)])
        path=HERE/'dense.csv'
        with ThreadPoolExecutor(max_workers=5) as workers,path.open('wb') as out:
            out.write((HEADER+'\n').encode())
            for data in workers.map(part,tasks):out.write(data)
    result={}
    cube_list={isqrt(p**3):p for p in primes(3000) if 32<=isqrt(p**3)<=150000}
    for w in (2,6,30):
        rs=[]
        with path.open() as f:
            for row in csv.DictReader(f):
                if int(row['W'])==w:rs.append({k:int(v) for k,v in row.items()})
        failed=[r for r in rs if r['strict_bad']]
        assert not any(r['upper_bad'] for r in rs)
        assert all(r['cubes']==int(r['N'] in cube_list and w%cube_list[r['N']]!=0) for r in rs if r['N']<=150000)
        first=next(iter(failed),None)
        row=dict(shells=len(rs),failed_shells=len(failed),strict_bad_members=sum(r['strict_bad'] for r in rs),
                 first=first,first_factors=factors(first['first_bad']) if first else None,
                 cube_exceptions_on_all_149969_shells=sum(w%p!=0 for p in cube_list.values()))
        if w==6:
            assert [r['N'] for r in rs]==list(range(32,150001))
            row['sample_145000']=next(r for r in rs if r['N']==145000)
            row['sample_145000_factors']=factors(row['sample_145000']['first_bad'])
            assert row['sample_145000_factors']==[2731,2731,2819]
        if w==30:row['samples']=rs
        result[w]=row
    write(ROOT/'receipts'/'dense_summary.json',dict(evidence_class='RETROSPECTIVE_CONTROL',wheels=result))
if __name__=='__main__':run()
