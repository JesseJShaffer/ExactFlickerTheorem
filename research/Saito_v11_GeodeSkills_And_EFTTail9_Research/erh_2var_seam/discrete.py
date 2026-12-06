"""Integer sources, proper factor coordinates and physical chiral labels."""
from math import isqrt

def character(n,d):
    sign=1
    n%=d
    while n:
        while n%2==0:
            n//=2
            if d%8 in (3,5):sign=-sign
        if n%4==d%4==3:sign=-sign
        n,d=d%n,n
    return sign if d==1 else 0

def locate(x,p,A,K=7):
    cof,rem=divmod(x,p)
    t,r=divmod(x,A)
    T,s=divmod(t,K)
    assert p*cof+rem==x
    assert t*A+r==x
    assert T*(A*K)+s*A+r==x
    return [T,s,r,cof,rem]

def prime_source_list(cap):
    assert cap>=2
    mark=bytearray(cap+1)
    for p in range(2,isqrt(cap)+1):
        if mark[p]:continue
        for n in range(p*p,cap+1,p):mark[n]=1
    return [p for p in range(2,cap+1) if not mark[p]]

def power_sources(cap,d):
    primes=prime_source_list(cap)
    bank_max=cap
    assert isqrt(cap)<=bank_max
    rows=[]
    for p in primes:
        n=p;a=1;sgn=character(p,d)
        while n<=cap:
            frame=locate(n,p,30*d)
            assert frame[-1]==0
            rows.append((p,a,n,0 if sgn==0 else sgn if a%2 else 1,n%4))
            n*=p;a+=1
    assert rows
    return rows,dict(prime_bank_max=bank_max,max_target=cap,carrier_count=len(rows),
                     wave_shear_checked=len(rows),axis='physical_m',chiral_mod4=True)
