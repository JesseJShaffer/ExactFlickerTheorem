"""Independent half-integer gamma and unbinned prime-power check of the recon discrepancy."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from functools import lru_cache
import json
from mpmath import iv
from optimize import DS,Context,serialize
from arch import number,box,span
def traditional_primes(lim):
    bits=bytearray([1])*(lim+1);bits[:2]=bytes(2)
    for p in range(2,isqrt(lim)+1):
        if bits[p]:bits[p*p::p]=bytes((lim-p*p)//p+1)
    return [p for p in range(lim+1) if bits[p]]
@lru_cache(maxsize=32768)
def price(p,k):
    scale=1<<85
    # b = floor(scale / n^(3/2)) from two exact integer inequalities.
    n=p**k;b=isqrt(scale**2//n**3);assert b*b*n**3<=scale**2<(b+1)**2*n**3
    l=iv.ln(p);v=span(F(b,scale),F(b+1,scale))*l
    return v,v*l*k
def main():
    rows=[]
    for d in DS:
        for h in ([2,4] if d in (163,427) else [2]):
            X=isqrt(d**h);a=b=number(0)
            for p in traditional_primes(X):
                if p==2:cp=1 if (-d)%8 in (1,7) else -1
                else:
                    r=pow(-d,(p-1)//2,p);cp=-1 if r==p-1 else r
                    assert cp in (-1,0,1)
                k=1;n=p
                while n<=X:
                    if w:=1+cp**k:
                        u,v=price(p,k);a+=w*u;b+=w*v
                    k+=1;n*=p
            # sigma=3/2, a=1, psi(3/2)=2-gamma-2ln2, trigamma(3/2)=pi²/2-4.
            g=2-iv.euler-2*iv.ln(2);t=iv.pi**2/2-4
            r1=number(F(8,3))+iv.ln(d/(4*iv.pi**2))/2+g-a
            r2=r1+number(F(40,9))-t-b
            p,q=Context(d,h).rhs(F(3,2))
            for x,y in ((p,r1),(q,r2)):assert x.a<=y.b and y.a<=x.b
            row={'D':d,'theta2':h,'direct_RHS1_1e12':box(r1,10**12),'direct_RHS2_1e12':box(r2,10**12),
                 'direct_pair_limit_minus_RHS2_1e12':box(4-r2,10**12),'direct_single_minus_RHS2_1e12':box(2-r2,10**12)}
            if h==4:assert row['direct_pair_limit_minus_RHS2_1e12'][0]>0 and row['direct_single_minus_RHS2_1e12'][1]<0
            rows.append(row)
    Path(__file__).with_name('recon_check.json').write_text(serialize(dict(evidence_class='CERTIFIED_FINITE',sigma='3/2',rows=rows)))
if __name__=='__main__':main()
