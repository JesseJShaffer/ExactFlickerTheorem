"""Whole-shell late discrepancy enclosure from prime-set ranks at quotient endpoints."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import gcd, isqrt, lcm
from pathlib import Path
import subprocess, sys, tempfile
from itertools import islice

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "reset"))
from primorial import Reset, schedule, prime_stream
SCALE = 10**12


def ceil_div(n, d):
    return -(-n // d)


def floor_root(n, k):
    if k == 1:
        return n
    if k == 2:
        return isqrt(n)
    lo, hi = 0, 1 << ceil_div(n.bit_length(), k)
    while hi - lo > 1:
        m = (hi + lo) // 2
        if m**k <= n:
            lo = m
        else:
            hi = m
    return lo


def prefix_counts(x):
    """Every retained composite has a least owner. Remove it at p^2 onset."""
    r = isqrt(x)
    small = [0] + [v-1 for v in range(1, r+1)]
    large = [0] + [x//j-1 for j in range(1, r+1)]
    for p in range(2, r+1):
        if small[p] == small[p-1]:
            continue
        prior = small[p-1]
        stop = min(r, x//(p*p))
        split = min(stop, r//p)
        for j in range(1, split+1):
            large[j] -= large[j*p] - prior
        for j in range(split+1, stop+1):
            large[j] -= small[(x//j)//p] - prior
        for v in range(r, p*p-1, -1):
            small[v] -= small[v//p] - prior
    return lambda j: large[j] if j <= r else small[x//j]


def records(n, t, executable):
    if executable is None:
        l, m, u = n*n, n*n+n, n*n+2*n
        a, b, c = (prefix_counts(x) for x in (l, m, u))
        threshold = prefix_counts(t)(1)
        for j in range(2, u//(t+1)+1):
            left, mid, right = max(threshold, a(j)), max(threshold,b(j)), c(j)
            if right > left:
                yield j, mid-left, right-mid
    else:
        with subprocess.Popen([str(executable),str(n),str(t)],stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                yield tuple(map(int,line.split()))
            if proc.wait():
                raise RuntimeError("Prime-prefix backend failed")


@lru_cache(None)
def log_table(i):
    # log((1024+i)/1024) via the positive atanh series, z<=1/3.
    u, v = i, 2048+i
    a = SCALE*u//v
    b = ceil_div(SCALE*u,v)
    # The first summand below is 2*z, and later terms are z^(2k+1)/(2k+1).
    lo, hi = 2*a, 2*b
    for k in range(3,36,2):
        a = a*u*u//(v*v)
        b = ceil_div(b*u*u,v*v)
        lo += 2*a//k
        hi += ceil_div(2*b,k)
    # 2*(1/3)^37/(37*(1-1/9))*SCALE < 1
    return lo,hi+1


def log_int(q):
    e = q.bit_length()-1
    unit = 1 << e
    mantissa, rem = divmod(q*1024,unit)
    den = mantissa*unit
    lo,hi = log_table(mantissa-1024)
    base_lo,base_hi = log_table(1024)
    t = SCALE*rem//den
    # z-z^2/2 <= log(1+z) <= z; here 0<=z<1/1024.
    correction = ceil_div(SCALE*rem*rem,2*den*den)
    return e*base_lo+lo+t-correction, e*base_hi+hi+t+1


def banks_for(n):
    canonical={1:20,2:0,3:0,5:0,6:-20,10:-20,15:-20,30:-20}
    rms={1:20,2:-1,3:-1,5:0,6:-17,10:-16,15:-16,30:-32}
    banks={'canonical_30':(30,20,canonical),'minimum_jump_30':(30,20,rms)}
    for name,bank in [('sharp_30_k1',Reset([2,3,5],1)),('distributed_210_k2',Reset([2,3,5,7],2)),('distributed_257primorial_k2',Reset(list(islice(prime_stream(),55)),2)),('N_schedule',schedule(n)[0])]:
        if bank is None:
            continue
        den=lcm(*(v.denominator for v in bank.jumps.values()))
        banks[name]=(bank.period,den,{k:int(v*den) for k,v in bank.jumps.items()})
    return banks


def enclose(n, beta, executable=None, bank_name=None):
    if n<2 or not Fraction(1)<beta<2:
        raise ValueError("Expected N>=2 and 1<beta<2")
    l,m,u=n*n,n*n+n,n*n+2*n
    precision_root=floor_root(n**beta.numerator*SCALE**beta.denominator,beta.denominator)
    t=precision_root//SCALE
    banks=banks_for(n)
    if bank_name is not None:
        if bank_name not in banks:
            raise ValueError(f"Bank {bank_name!r} has no active head at this N or is unknown")
        banks={bank_name:banks[bank_name]}
    scheduled,next_prime=schedule(n)
    totals={name:[0,0] for name in banks}
    digest=sha256()
    seen=marks=0
    for j,left,right in records(n,t,executable):
        digest.update(f"{j} {left} {right}\n".encode())
        lo_sum=hi_sum=0
        for count,start,end in [(left,l,m),(right,m,u)]:
            if count:
                lo_sum+=count*log_int(max(t,start//j)+1)[0]
                hi_sum+=count*log_int(end//j)[1]
        marks+=left+right
        seen+=1
        for name,(period,den,weights) in banks.items():
            w=weights.get(gcd(j,period),0)
            totals[name][0]+=min(w*lo_sum,w*hi_sum)
            totals[name][1]+=max(w*lo_sum,w*hi_sum)
    for j in range(2,u*SCALE//precision_root+1):
        length_lo=max(0,u*SCALE//j-max(ceil_div(l*SCALE,j),precision_root+1))
        length_hi=max(0,ceil_div(u*SCALE,j)-max(l*SCALE//j,precision_root))
        for name,(period,den,weights) in banks.items():
            w=weights.get(gcd(j,period),0)
            totals[name][0]-=max(w*length_lo,w*length_hi)
            totals[name][1]-=min(w*length_lo,w*length_hi)
    out={name:[x*10**6//(banks[name][1]*SCALE*n),ceil_div(y*10**6,banks[name][1]*SCALE*n)] for name,(x,y) in totals.items()}
    return {'N':n,'beta':str(beta),'positive_count_windows':seen,'marks':marks,'half_window_counts_sha256':digest.hexdigest(),
            'growth_schedule':{'head_size':len(scheduled.primes) if scheduled else 0,'first_excluded_prime':next_prime},
            'square_root_of_largest_prefix':isqrt(u),'D_over_N_millionths':out}


def build(path):
    subprocess.run(['c++','-O3','-std=c++17',str(HERE/'quotient_counts.cpp'),'-o',str(path)],check=True)


if __name__=='__main__':
    import json
    p=ArgumentParser(description=__doc__)
    p.add_argument('N',type=int)
    p.add_argument('--beta',type=Fraction,default=Fraction(9,8))
    p.add_argument('--engine',choices=['auto','python'],default='auto')
    p.add_argument('--bank',choices=['canonical_30','minimum_jump_30','sharp_30_k1','distributed_210_k2','distributed_257primorial_k2','N_schedule'],help='Report one named comparison, or the input-derived growing schedule when active.')
    a=p.parse_args()
    with tempfile.TemporaryDirectory() as work:
        engine=None
        if a.engine=='auto' and a.N<=4294967295:
            engine=Path(work)/'count'
            build(engine)
        print(json.dumps(enclose(a.N,a.beta,engine,a.bank),indent=2))
