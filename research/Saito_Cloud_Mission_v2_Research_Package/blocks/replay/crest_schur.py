"""Exact minimum-variance primorial crest with the suppressed-prefix constraints."""
import argparse
import hashlib
import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import tempfile,subprocess
from math import gcd, lcm, prod


def bareiss(matrix, rhs):
    """Solve a positive-definite integer matrix with an integer RHS."""
    size = len(rhs)
    work = [list(row) + [entry] for row, entry in zip(matrix, rhs)]
    last = 1
    for col in range(size - 1):
        pivot = work[col][col]
        assert pivot > 0
        for i in range(col + 1, size):
            for j in range(col + 1, size + 1):
                n, remainder = divmod(pivot * work[i][j] - work[i][col] * work[col][j], last)
                assert remainder == 0
                work[i][j] = n
            work[i][col] = 0
        last = pivot
    sol = [F(0)] * size
    for i in reversed(range(size)):
        sol[i] = (F(work[i][-1]) - sum(work[i][j] * sol[j] for j in range(i+1, size))) / work[i][i]
    assert all(sum(a*b for a, b in zip(row, sol)) == q for row, q in zip(matrix, rhs))
    return sol


def log_bounds_at_most_two(v):
    t = (v - 1) / (v + 1)
    assert 0 <= t <= F(1, 3)
    steps = 22
    lo = 2 * sum(t ** (2*i+1) / (2*i+1) for i in range(steps))
    return lo, lo + 2 * t**(2*steps+1) / ((2*steps+1)*(1-t*t))


def log_prime(p):
    k = p.bit_length()-1
    a, b = log_bounds_at_most_two(F(2))
    c, d = log_bounds_at_most_two(F(p, 2**k))
    return k*a+c, k*b+d


def rational(x):
    return [x.numerator, x.denominator]


def run(primes, first):
    W = prod(primes)
    mu, jordan = {}, {}
    for r in range(len(primes)+1):
        for s in combinations(primes, r):
            f = prod(s)
            mu[f] = (-1)**r
            jordan[f] = prod(p*p-1 for p in s)
    ds = sorted(mu)
    fs = ds[1:]
    pinned = [d for d in ds if d < first]
    # x_d=sum_{d|f} mu(f/d) z_f, with z_1=0.
    C = [[mu[f//d] if f % d == 0 else 0 for f in fs] for d in pinned]
    J = jordan[W]
    scales = [J//jordan[f] for f in fs]
    gram = [[sum(a*b*s for a,b,s in zip(row, other, scales)) for other in C] for row in C]
    lam = bareiss(gram, [mu[d]*(W//d) for d in pinned])
    z = {1: F(0)}
    for idx,f in enumerate(fs):
        z[f] = F(scales[idx], W)*sum(row[idx]*a for row,a in zip(C,lam))
    x = {d: sum(mu[f//d]*z[f] for f in ds if f % d == 0) for d in ds}
    b = {d: d*x[d] for d in ds}
    assert all(sum(x[d] for d in ds if d%f==0) == z[f] for f in ds)
    assert all(b[d] == mu[d] for d in pinned)
    assert all(sum(b[d] for d in ds if j % d == 0) == 0 for j in range(2, first))
    assert sum(b[d] for d in ds if first % d == 0) == 1
    denom = lcm(*(v.denominator for v in b.values()))
    numer = {d: int(b[d]*denom) for d in ds}
    jumps = {g: sum(numer[d] for d in ds if g%d==0) for g in ds}
    variance = sum(jordan[f]*z[f]**2 for f in fs) / 12
    # Every intermediate physical height equals -sum b_d*{j/d}.
    # This bounds the signed 128-bit arithmetic even on the largest production bank.
    assert 10*sum(abs(v) for v in numer.values()) < 2**126
    last = primes[-1]
    base_divisors = [d for d in ds if d%last]
    feed = [f"{W} {last} {len(base_divisors)}"]
    feed += [f"{d} {jumps[d]} {jumps[d*last]}" for d in base_divisors]
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'extrema'
        subprocess.run(['c++','-std=c++17','-O3',str(Path(__file__).with_name('extrema.cpp')),'-o',str(exe)],check=True)
        result=subprocess.run([exe],input='\n'.join(feed)+'\n',text=True,capture_output=True,check=True)
    h_min,h_max=map(int,result.stdout.split())
    low = high = F(0)
    for p in primes:
        left, right = log_prime(p)
        u, v = -z[p]*left, -z[p]*right
        low += min(u,v)
        high += max(u,v)
    scale = 10**12
    coeff_hash = hashlib.sha256(json.dumps([[d,numer[d]] for d in ds], separators=(',',':')).encode()).hexdigest()
    return dict(period=W, divisor_count=len(ds), pinned=pinned, schur_dimension=len(pinned),
                physical_extrema_all_addresses=True, prefix_suppressed_through=first-1,
                first_correction=first, first_jump=1, denominator=denom, numerators=numer,
                coefficient_sha256=coeff_hash, variance=rational(variance),
                min_height=rational(F(h_min,denom)), max_height=rational(F(h_max,denom)),
                span=rational(F(h_max-h_min,denom)),
                drift_floor_ceil_trillionths=[int(low*scale//1),int(-((-high*scale)//1))])


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True)
    args=parser.parse_args()
    primes=[2,3,5,7,11,13,17,19,23]
    bank=run(primes,29)
    with open(args.output,'w') as output:
        json.dump(bank,output,indent=2)
        output.write('\n')
