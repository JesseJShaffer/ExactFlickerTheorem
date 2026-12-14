"""Independent literal pair enumeration on the smallest physical triangle."""
import json
from bisect import bisect_left
from math import isqrt
from pathlib import Path

def main():
    row=json.loads((Path(__file__).parent/'receipt.json').read_text())['rows'][0]
    D=row['D'];assert D==163
    A=row['A'];t=1<<44
    primes=[n for n in range(D*D+1,2*D*D+1) if all(n%i for i in range(2,isqrt(n)+1))]
    def chi(n):
        c=pow(n,(D-1)//2,D)
        return -1 if c==D-1 else c
    cuts=[s['upper'] for s in row['bands']]
    cells=[[[0,0,0] for _ in range(64)] for _ in cuts]
    pts=[(p,4*int(chi(p)<0)+2*int(p%4==3)+(p//A%2),t//p) for p in primes]
    for i,(a,k,av) in enumerate(pts):
        if chi(a*a-1)<0:continue
        for b,m,bv in pts[i+1:]:
            x=cells[bisect_left(cuts,a*b)][8*k+m]
            x[0]+=1;x[1]+=av*bv;x[2]+=(av+1)*(bv+1)
    assert cells==[s['cells'] for s in row['bands']]
    print('Independent D=163 literal pair census matched all 576 signed/address cells, including reciprocal endpoints.')
if __name__=='__main__':main()
