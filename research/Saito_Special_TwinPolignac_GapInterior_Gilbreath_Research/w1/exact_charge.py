"""Print exact prime exponent vectors by species using the ordered physical residuals."""
from support import ROOT,primes,isqrt,gcd
from collections import Counter
from hashlib import sha256
import argparse,sys
import numpy as np
def confirm_seal():
    lines=(ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines()
    assert len(lines)==8
    for line in lines:
        h,path=line.split();assert sha256((ROOT/path).read_bytes()).hexdigest()==h
def blocks(X,d,W):
    z=isqrt(X+210)
    for lo in range(X//2+1,X+1,1<<18):
        span=min(X+1-lo,1<<18);addr=np.arange(lo,lo+span+d,dtype=np.int64);r=addr.copy()
        for p in primes(z):
            pp=p
            while pp<=addr[-1]:
                r[(-lo)%pp::pp]//=p;pp*=p
        a=addr[:span];ok=(np.gcd(a,W)==1)&(np.gcd(a+d,W)==1)
        s=np.where(r==addr,0,np.where(r>1,1,2));label=np.array([[0,1,2],[1,3,4],[2,4,5]])[s[:span],s[d:]]
        yield a[ok],label[ok],r[:span][ok],r[d:][ok]
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('X',type=int,choices=[10**6,10**7,10**8]);ap.add_argument('W',type=int,choices=[30,210]);ap.add_argument('d',type=int,choices=[2,4,6,12,30,210]);args=ap.parse_args()
    confirm_seal();expo=[Counter() for _ in range(6)]
    for _,lab,a,b in blocks(args.X,args.d,args.W):
        for k,q,t in zip(lab,a,b):
            bank=expo[k]
            if q>1:bank[int(q)]+=1
            if t>1:bank[int(t)]+=1
    print('species,prime,exponent')
    for k,bank in zip(('PA-PA','P-M','P-S','M-M','M-S','S-S'),expo):
        for q,t in sorted(bank.items()):print(k,q,t,sep=',')
if __name__=='__main__':main()
