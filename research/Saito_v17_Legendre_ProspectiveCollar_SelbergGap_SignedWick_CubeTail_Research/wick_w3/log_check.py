"""Independent integer atanh check of decimal display intervals and exact cube comparisons."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import json
from forecast import ROOT,dump
S=1<<256
def up(a,b):return -(-a//b)
def near(a,b):
    x=a-b;y=a+b
    lo=S*x//y;hi=up(S*x,y);s=t=0
    for j in range(110):
        s+=2*lo//(2*j+1);t+=up(2*hi,2*j+1)
        lo=lo*x*x//(y*y);hi=up(hi*x*x,y*y)
    return s,t+up(2*hi*y*y,221*(y*y-x*x))
two=near(2,1)
@cache
def ln(n):
    k=n.bit_length()-1;a,b=near(n,1<<k)
    return a+k*two[0],b+k*two[1]
def main():
    r=json.loads((ROOT/'receipts/wick_ladder.json').read_bytes());cnt=0
    for cell in r['rows']:
        n=cell['N']
        for sh in cell['shapes']:
            z=sh['z'];a,b=ln(2*n);c,d=ln(z);l,h=map(F,sh['s'])
            assert l<=F(a,d)<=F(b,c)<=h
            low,high=map(F,sh['z_over_cuberoot'])
            assert low**3*(n*n+2*n)<=z**3<=high**3*(n*n+2*n)
            assert sh['s_lt_1p5']==((2*n)**2<z**3);cnt+=1
    dump(ROOT/'receipts/wick_log_check.json',dict(evidence_class='CERTIFIED_FINITE',checked=cnt,atanh_terms=110,
       integer_precision_bits=256,interval_failures=0))
if __name__=='__main__':main()
