"""Certifying factor sheets at the narrow 23!–25! clips."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import factorial, prod
import os
import subprocess
import numpy as np
from native23 import WORK

SHIFTS=(2,24,5040,2310,factorial(11))


def logarithm(y):
    t=(y-1)/(y+1)
    lo=2*sum(t**(2*j+1)/(2*j+1) for j in range(18))
    return lo,lo+2*t**37/(37*(1-t*t))


@lru_cache(None)
def widths(n):
    base=factorial(n); e=base.bit_length()-1
    lo,hi=logarithm(Fraction(base,1<<e)); a,b=logarithm(Fraction(2))
    result={}
    for A,c in ((840,8),(2310,32)):
        k=c*(e*a+lo)**2//A
        assert k==c*(e*b+hi)**2//A
        result[A]=A*(1+k)
    return result


def merge(spans):
    intervals=[]
    for a,b in sorted(spans):
        assert a%2==b%2==1 and a<=b
        if intervals and a<=intervals[-1][1]+2: intervals[-1][1]=max(intervals[-1][1],b)
        else: intervals.append([a,b])
    return intervals


def narrow_clips(n):
    base=factorial(n); g=(n-1)*(n-2)//2
    for native in (False,True):
        origin=3*base//8+1 if native else 10081
        for rail in range(0,12,2):
            for d in SHIFTS:
                for A,width in widths(n).items():
                    length=width//2+g
                    yield native,rail,d,A,origin,origin+2*(length-1),g


def ranges(n):
    spans=[]
    for _,r,d,_,a,b,_ in narrow_clips(n):
        base=factorial(n)+r
        spans.extend([(a,b),(base-b,base-a),(base+d-b,base+d-a)])
    return merge(spans)


def species(factors):
    if len(factors) == 1:
        return 1
    depths = Counter(factors).values()
    one = sum(e == 1 for e in depths)
    even = sum(e % 2 == 0 for e in depths)
    odd = sum(e > 1 and e % 2 == 1 for e in depths)
    if not even and not odd:
        return 2
    if not one and not odd:
        return (3 if len(factors) == 2 else 4) if even == 1 else 5
    if not one and not even:
        if odd == 1:
            return 6 if len(factors) == 3 else 7 if len(factors) == 5 else 8
        return 9
    return 10 if not odd else 11 if not even else 12 if not one else 13


def source_batch(pair):
    a,b=pair
    text=''.join(f'{n}\n' for n in range(a,b+1,2))
    raw=subprocess.check_output(['factor'],input=text.encode())
    lines=raw.splitlines();tab=np.zeros(len(lines),dtype='<u8')
    assert len(lines)==(b-a)//2+1
    primes=set();codes=bytearray()
    for j,line in enumerate(lines):
        x,fs=line.split(b':'); fac=list(map(int,fs.split())); n=a+2*j
        assert int(x)==n and fac==sorted(fac) and prod(fac)==n
        primes.update(fac);codes.append(species(fac))
        if len(fac)>1:
            p=fac[0];assert p*p<=n and n//p>=p and n%p==0
            tab[j]=p
    return tab.tobytes(),sha256(raw).hexdigest(),primes,codes


def generate(n):
    allrows=[];path=WORK/f'narrow{n}.bin';part=path.with_suffix(f'.{os.getpid()}.part')
    primes=set()
    with part.open('wb') as f, (WORK/f'narrow{n}_species.bin').open('wb') as sp, ThreadPoolExecutor(max_workers=int(os.getenv('BATCH23_GOLD_WORKERS','2'))) as pool:
        for a,b in ranges(n):
            dig=sha256(); chunks=[]
            jobs=((lo,min(b,lo+2*(2048-1))) for lo in range(a,b+1,4096))
            for data,h,fs,codes in pool.map(source_batch,jobs):
                primes.update(fs);sp.write(codes)
                f.write(data);dig.update(data);chunks.append(h)
            allrows.append([a,b,dig.hexdigest(),sha256(''.join(chunks).encode()).hexdigest()])
    part.replace(path)
    (WORK/f'narrow{n}_factors.txt').write_text(''.join(f'{p}\n' for p in sorted(primes)))
    print('verified narrow sheets',n,flush=True)
    return allrows

if __name__=='__main__':
    from native23 import receipt
    receipt('gold_sheets23',{n:generate(n) for n in (23,24,25)})
