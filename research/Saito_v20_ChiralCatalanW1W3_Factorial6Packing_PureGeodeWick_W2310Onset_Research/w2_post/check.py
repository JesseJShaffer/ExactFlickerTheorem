"""Verify sealed W2 prices against a CRT reference and physical square-shell census."""
from fractions import Fraction
from math import gcd, isqrt, lcm
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import json
import random
import subprocess
import sys

from w2_post.reference import primes, reprice
from post.guard import check as check_seal


def physical(n):
    l=n*n
    length=2*n
    alive=bytearray([1])*length
    for p in primes(isqrt(l+length)):
        start=(-l-1)%p
        alive[start::p]=bytes(len(range(start,length,p)))
    return [sum(bit for i,bit in enumerate(alive) if (l+i+1)%4==r) for r in (1,3)]


def controls(exe):
    rng=random.Random(202037)
    tests=[]
    expected=[]
    wheels=(2,6,30,210,2310,30030,510510)
    for i in range(2400):
        w=wheels[i%len(wheels)]
        m={2:8,6:24,30:360,210:720,2310:720,30030:1440,510510:1440}[w]
        r=rng.randrange(m)
        while gcd(r,m)>1:r=(r+1)%m
        d=rng.randrange(1,400)
        while gcd(d,w)>1:d+=1
        period=lcm(w,m)
        lo=rng.randrange(10**10,10**12)
        hi=lo+d*period+rng.randrange(1,d*period)
        a=r*pow(d,-1,m)%m
        begin=lo//d+1
        end=hi//d
        first=begin+(a-begin)%m
        # Direct quotient iteration independently checks the C++ complete-tile price.
        value=sum(gcd(u,w)==1 for u in range(first,end+1,m))
        tests.append(f'{w} {m} {r} {d} {lo} {hi}')
        expected.append(value)
    proc=subprocess.run([exe,'crt'],input='\n'.join(tests)+'\n',text=True,capture_output=True,check=True)
    assert [int(x) for x in proc.stdout.split()] == expected
    return len(tests)


def run(root, dest):
    if root.resolve()!=Path(__file__).resolve().parents[1]:
        raise ValueError('root must be the release containing this verifier')
    seal_sha256=check_seal()
    cond=json.loads((root/'forecasts/F3.json').read_text())
    raw=json.loads((root/'forecasts/F4.json').read_text())
    totals={};audits=[];rechecked=0;rows_checked=0
    repriced_ids=[]
    for f,track in [(cond,'conditioned'),(raw,'strict_raw')]:
        for cell in f['cells']:
            n,w,m=cell['N'],cell['W'],cell['M']
            assert cell['track']==track and cell['max_period']<=2*n
            if n not in totals:
                totals[n]=physical(n)
            actual=totals[n]
            assert cell['prime_floor_total']<=sum(actual)
            if m>1:
                ratio=[]
                for lower,count in zip(cell['lane_floors'],actual):
                    assert 0<=lower<=count
                    eff=Fraction(lower,count);ratio.append([eff.numerator,eff.denominator])
                audits.append([track,n,w,m,*ratio])
            else:
                assert cell['prime_floor_total']==0
                audits.append([track,n,w,m,[0,1],[0,1]])
            rows_checked+=1
            if track=='conditioned' and (n,m) in {(65536,144),(65536,720),(262144,720)}:
                for row in cell['rail_rows']:
                    if row[1]>row[5]:
                        assert reprice(n,w,m,row[0])==[row[1],row[3],row[4],row[5]],(n,w,m,row)
                        rechecked+=1
                        repriced_ids.append([n,w,m,row[0],row[1],row[3],row[4],row[5]])
    with TemporaryDirectory() as td:
        exe=str(Path(td)/'packing')
        subprocess.run(['g++','-O3','-std=c++17',str(root/'w2/packing.cpp'),'-o',exe],check=True)
        control_count=controls(exe)
        mut=subprocess.check_output([exe,'traps'],text=True).strip()
        assert mut=='out_of_horizon rejected; nonradical rejected'
    results={'w2_factorial6_packing':dict(forecast_seal_sha256=seal_sha256,repriced_positive_rails=rechecked,crt_complete_tile_controls=control_count,
               repriced_sha256=hashlib.sha256(json.dumps(repriced_ids,separators=(',',':')).encode()).hexdigest(),
               repriced_schema=['N','W','M','r','supply','simple','pair','star'],repriced_rails=repriced_ids,
               unsigned_M1='Every M=1 total floor was zero, so the trivial certified floor and mass lower are zero on both lanes.',
               physical_counts=totals,efficiency_schema=['track','N','W','M','positive_ratio','negative_ratio'],
               efficiencies=audits,physical_violations=0,checked_cells=rows_checked,mst=cond['mst']),
             'w2_strict_raw_atlas':dict(cells=len(raw['cells']),radical_rejections=raw['ineligible'],
               anchor=[[c['N'],c['M'],c['final_surviving_source']] for c in raw['cells'] if c['W']==6 and c['M'] in (1,4)],
               physical_violations=0),
             'mutation_w2':dict(tests=['d=2N+1','rad(M) does not divide W'],rejected=2,mutant_bounds_emitted=0)}
    dest.mkdir(parents=True,exist_ok=True)
    for name,data in results.items():
        (dest/(name+'.json')).write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root',type=Path,nargs='?',default=Path(__file__).resolve().parents[1])
    parser.add_argument('dest',type=Path,nargs='?')
    args=parser.parse_args()
    run(args.root,args.dest or args.root/'receipts')
