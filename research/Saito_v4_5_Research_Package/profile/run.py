"""Independent divisor-profile test using exact factorial valuation and GPF products."""
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
import argparse
import json


def primes(t):
    sieve=bytearray([1])*(t+1)
    sieve[:2]=b'\0\0'
    for p in range(2,isqrt(t)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((t-p*p)//p+1)
    return [p for p in range(2,t+1) if sieve[p]]


def nth_root(a,k):
    lo,hi=0,1<<(1+(a.bit_length()+k-1)//k)
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**k<=a:
            lo=mid
        else:
            hi=mid
    return lo


def valuation_delta(l,u,p):
    v,power=0,p
    while power<=u:
        v+=u//power-l//power
        power*=p
    return v


def audit(n):
    l,u=n*n,n*n+2*n
    T=nth_root(n**9,8)
    ps=primes(T)
    slots=list(range(l+1,u+1))
    for p in ps:
        start=(-(l+1))%p
        for k in range(start,len(slots),p):
            while slots[k]%p==0:
                slots[k]//=p
    rows={}
    for e in range(1,211):
        if 210%e:
            continue
        actual=prod(q for k,q in enumerate(slots,l+1) if q>1 and (k//q)%e==0)
        lo,hi=l//e,u//e
        total=prod(range(lo+1,hi+1))
        lower_product=prod(p**valuation_delta(lo,hi,p) for p in ps)
        assert total==actual*lower_product
        rows[e]={'floor_log2':actual.bit_length()-1,
                 'product_sha256':sha256(actual.to_bytes((actual.bit_length()+7)//8,'big')).hexdigest()}
    return dict(N=n,threshold=T,divisor_products=rows)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    data=[audit(n) for n in (394,1000,10000)]
    path=Path(__file__).with_name('profile.json')
    raw=json.dumps(data,indent=2)+'\n'
    if args.write:
        path.write_text(raw)
    else:
        assert raw==path.read_text()
    print('Uncentered profile: exact factorial and cofactor products agree for all divisors of 210.')


if __name__=='__main__':
    main()
