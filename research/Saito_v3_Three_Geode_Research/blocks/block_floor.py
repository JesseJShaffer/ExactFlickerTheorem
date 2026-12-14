"""Produce a directed finite residual-norm certificate for squarefree factorial banks."""
from array import array
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TICK = 10**6
NORM_TICK = 10**15
ETA = F(1227, 4000)
BINS = 256

def ceildiv(x, d):
    return -(-x // d)

def mobius_table(n):
    values = array('b', [1]) * (n + 1)
    values[0] = 0
    marked = bytearray(n + 1)
    primes = []
    for p in range(2, n + 1):
        if marked[p]:
            continue
        primes.append(p)
        for i in range(p, n + 1, p):
            marked[i] = 1
            values[i] = -values[i]
        for i in range(p*p, n + 1, p*p):
            values[i] = 0
    return values, primes

def parameters(q):
    mu, primes = mobius_table(2*q)
    if q not in primes or q <= 3:
        raise ValueError("The head boundary must be prime and exceed 3.")
    p = primes[primes.index(q)-1]
    # 2*p always qualifies. Below 2*q, every even squarefree candidate
    # has its greatest factor strictly below q.
    balance = next(s for s in range(q+1, 2*p+1, 2) if mu[s])
    mu = mu[:q]
    fine = 1 << (100 + 3*q.bit_length())
    lo = sum((fine*v)//d for d, v in enumerate(mu) if v)
    hi = sum(ceildiv(fine*v,d) for d, v in enumerate(mu) if v)
    left = -balance*TICK*hi // fine
    right = ceildiv(-balance*TICK*lo, fine)
    centre = (left+right)//2
    radius = max(centre-left, right-centre)
    return mu, p, balance, centre, radius

def py_cells(mu, s, end, centre, radius):
    q = len(mu)
    # The number of divisors hitting a cell is at most q. Python integers
    # remain available for custom heads outside the signed array's range.
    raw = array('i', [0]) * end if q < 2**31 else [0]*end
    for d, v in enumerate(mu):
        if v:
            for j in range(d, end, d):
                raw[j] += v
    height = 0
    for j in range(1, q):
        height += raw[j]
        if height != 1:
            raise AssertionError("invalid head")
    out = []
    lo=q
    while lo<end:
        hi = min(end, lo + max(1, lo//BINS))
        total = 0
        for j in range(lo,hi):
            height += raw[j]
            n=j//s
            total += abs((1-height)*TICK-n*centre)+n*radius
        out.append((lo,hi,total))
        lo=hi
    return out

def cells(mu, s, end, centre, radius, exe):
    q = len(mu)
    bound_h = end*q
    bound_sum = ((1+bound_h)*TICK + end*(abs(centre)+radius))*end
    safe = (max(q,end,abs(centre),radius,s)<2**62 and q<2**31
            and bound_h<2**62 and bound_sum<2**126)
    if exe is None or not safe:
        return py_cells(mu, s, end, centre, radius)
    r = subprocess.run([str(exe),*map(str,(q,s,end,TICK,centre,radius,BINS))],
                       input=mu.tobytes(), stdout=subprocess.PIPE, check=True)
    return [tuple(map(int,l.split())) for l in r.stdout.splitlines()]

def make_row(q, multiplier, exe, ratios):
    mu,p,s,b,e = parameters(q)
    end = q*multiplier
    bins = cells(mu,s,end,b,e,exe)
    if q < 100 and exe:
        assert bins == py_cells(mu,s,end,b,e)
    front = 0
    next_j=q
    for lo,hi,u in bins:
        assert lo==next_j and hi==min(end,lo+max(1,lo//BINS)) and u>=0
        front += ceildiv(NORM_TICK*u, TICK*lo*(lo+1))
        next_j=hi
    assert next_j==end
    # |1+sum b_d/2| + sum |b_d|/2 via the centred residue of each d.
    tail_num = abs((2+sum(mu))*TICK+b) + sum(map(abs,mu))*TICK + abs(b) + 2*e
    tail=ceildiv(NORM_TICK*tail_num,2*TICK*end)
    norm = F(front+tail,NORM_TICK)
    evidence=[]
    for ratio in ratios:
        lam=ratio*ratio
        lower,upper = lam-1-(lam+1)*norm, lam-1+(lam+1)*norm
        net=lower-ETA*upper
        kappa = F(1,200) if ratio == F(100101,100000) else F(1,2)
        prime_fraction=max(F(0),(lower-kappa*(lam-1)/2)/((8-kappa)*ratio*(ratio-1)))
        surplus_fraction=max(F(0),net/(8*ratio*(ratio-1)))
        evidence.append(dict(c=str(ratio),prime_lower=str(lower),prime_upper=str(upper),
                             native_net_lower=str(net),shell_mass_threshold=str(kappa),
                             liminf_prime_shell_fraction=str(prime_fraction),
                             liminf_strict_native_shell_fraction=str(surplus_fraction)))
    return dict(head_largest_prime=p,next_missing_prime=q,balancing_divisor=s,
                end_exclusive=end,number_of_head_coefficients=sum(map(abs,mu)),
                balance_centre_ticks=b,balance_radius_ticks=e,balance_tick_den=TICK,
                bins=len(bins),cells_sha256=sha256(json.dumps(bins,separators=(',',':')).encode()).hexdigest(),
                norm_tick_den=NORM_TICK,front_upper_ticks=front,tail_upper_ticks=tail,
                norm_upper=str(norm),bounds=evidence)

def main():
    pa=argparse.ArgumentParser(description=__doc__)
    pa.add_argument('--write',action='store_true')
    pa.add_argument('--python-only',action='store_true')
    pa.add_argument('--head',type=int,help="Custom next prime; prints a new certificate.")
    pa.add_argument('--multiple',type=int,default=1000)
    a=pa.parse_args()
    cases=[(17,20),(1009,512),(10007,1000),(50021,1000)]
    if a.head:
        if a.multiple<2: pa.error("The multiple must be at least two.")
        cases=[(a.head,a.multiple)]
    with tempfile.TemporaryDirectory() as temp:
        exe=None
        compiler=shutil.which('g++') or shutil.which('clang++')
        if compiler and not a.python_only:
            exe=Path(temp)/'residual_cells'
            subprocess.run([compiler,'-O3','-std=c++17',str(HERE/'residual_cells.cpp'),'-o',str(exe)],check=True)
        rows=[make_row(q,m,exe,[F(100101,100000),F(10019,10000)]) for q,m in cases]
    data=dict(method="centred density-two prefix residual, unnormalised by A30",debit=str(ETA),rows=rows)
    target=HERE/'block_receipt.json'
    if a.head:
        print(json.dumps(data,indent=2))
    elif a.write:
        target.write_text(json.dumps(data,indent=2)+'\n')
    else:
        assert json.loads(target.read_text())==data
        print("Block residuals: all quotient covers and rational margins verified.")
if __name__=='__main__':
    main()
