"""Independent number-boundary canaries, including a binary64 negative control."""
from fractions import Fraction as F
from math import isqrt,sqrt
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent
def newton(x):
    if x<1:return x
    k=1<<((x.bit_length()+1)//2)
    while True:
        t=(k+x//k)//2
        if t>=k:return k
        k=t
def run():
    rows=[]
    for p in (8,32,53,66,86,140,256):
        d=1<<p
        y=newton(2*d*d)
        assert y==isqrt(2*d*d) and y*y<2*d*d<(y+1)**2
        a=b=1
        while b<8*d:a,b=a+2*b,a+b
        c,e=a+2*b,a+b
        assert (a*a-2*b*b)*(c*c-2*e*e)==-1
        assert F(y,d)<min(F(a,b),F(c,e))<=max(F(a,b),F(c,e))<F(y+1,d)
        rows.append([p,str(y),str(int(sqrt(2)*d)-y)])
    n=2**27
    assert isqrt(n*n-1)==n-1 and int(sqrt(n*n-1))==n
    (ROOT/'receipts'/'rounding_canaries.json').write_text(json.dumps({'sqrt2_precision_floor_and_binary64_error':rows,'first_tested_square_edge':[n,n*n-1,n-1,n],'float_usage':'negative control only'},separators=(',',':'))+'\n')
if __name__=='__main__':run()
