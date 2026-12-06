"""V9 raw quadratic-character moving prime-power packet on the v12 physical shell."""
import argparse
from functools import cache
from hashlib import sha256
import json
from math import comb, isqrt
from pathlib import Path
from mpmath.ctx_iv import MPIntervalContext

iv = MPIntervalContext()
iv.dps = 95
HERE = Path(__file__).resolve().parent
DS = (163, 427, 1007, 1483, 2683, 4027, 5923)
WINDOWS = ('W0', 'W1', 'FT1_1/3')
BITS = 70

def ticks(x, bits=BITS):
    bounds = []
    for side, (sign, man, exp, _) in enumerate(x._mpi_):
        numerator = -man if sign else man
        shift = exp + bits
        if shift >= 0:
            bounds.append(numerator << shift)
        else:
            denominator = 1 << -shift
            bounds.append(numerator // denominator if side == 0 else -(-numerator // denominator))
    return bounds

def integer_floor(x):
    lo, hi = ticks(x, 96)
    assert lo // 2**96 == hi // 2**96
    return lo // 2**96

def positive(x):
    if x.b <= 0:
        return iv.mpf(0)
    return x if x.a >= 0 else iv.mpf([0, x.b])

def maximum(x, y):
    if x.a >= y.b:
        return x
    if y.a >= x.b:
        return y
    return iv.mpf([max(x.a, y.a), max(x.b, y.b)])

def minimum(x, y):
    return -maximum(-x, -y)

def jacobi(a, n):
    assert n > 0 and n % 2
    a %= n
    sign = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0

def character(D, p):
    if p == 2:
        return 1 if -D % 8 in (1, 7) else -1
    c = jacobi(-D, p)
    z = pow(-D, (p-1)//2, p)
    assert z == c % p
    return c

@cache
def small_primes(cap):
    sieve = bytearray(b'\1')*(cap+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(cap)+1):
        if sieve[p]:
            sieve[p*p:cap+1:p] = bytes((cap-p*p)//p+1)
    return [p for p in range(2, cap+1) if sieve[p]]

def powers(lo, hi):
    if hi < lo:
        return []
    sources = small_primes(isqrt(hi))
    survivors = bytearray(b'\1')*(hi-lo+1)
    out = []
    for p in sources:
        start = max(p*p, -(-lo//p)*p)
        if start <= hi:
            survivors[start-lo::p] = bytes((hi-start)//p+1)
        n, e = p*p, 2
        while n <= hi:
            if n >= lo:
                out.append((n, p, e))
            n, e = n*p, e+1
    out.extend((lo+i, lo+i, 1) for i, yes in enumerate(survivors) if yes)
    out.sort()
    assert len(out) == len({n for n, _, _ in out})
    return out

def alternate_powers(lo, hi):
    if hi < lo:
        return []
    trial = [n for n in range(2, isqrt(hi)+1) if all(n%d for d in range(2,isqrt(n)+1))]
    out = []
    for n in range(lo, hi+1):
        for p in trial:
            if p*p>n:
                break
            if n%p==0:
                residue, e = n, 0
                while residue%p==0:
                    residue //= p
                    e += 1
                if residue==1:
                    out.append((n, p, e))
                break
        else:
            p = None
        if p is None or p*p>n:
            out.append((n, n, 1))
    return out

def c_full(h, m, j):
    s = iv.mpf(j) + iv.mpf(1)/2
    x = h*s/2
    symmetric = (iv.exp(x)-iv.exp(-x))/(2*x)
    return 2*h**2*symmetric**8*iv.exp(2*m*h*s)

def antiderivative(z):
    # e^{st}/s^8 times this polynomial integrates e^{st}(t-b)^7.
    v = iv.mpf(1)
    for k in (-7, 42, -210, 840, -2520, 5040, -5040):
        v = v*z + k
    return v

def c_cut(h, m, j, left, right):
    s = iv.mpf(j) + iv.mpf(1)/2
    acc = iv.mpf(0)
    for k in range(8):
        knot = (2*m-4+k)*h
        start = maximum(knot, left)
        if start.a >= right.b:
            continue
        assert start.b <= right.a
        top = iv.exp(s*right)*antiderivative(s*(right-knot))
        bottom = iv.exp(s*start)*antiderivative(s*(start-knot))
        acc += (-1)**k * comb(8, k) * (top-bottom)
    return 2*acc/(5040*h**6*s**8)

def offset_polynomial(D, window):
    a = D*D
    L = a*(D-1)
    R = (L//2)//3
    coefs = {'W0': [1], 'W1': [0, L, -1], 'FT1_1/3': [0, 0, 3*R, -2]}[window]
    return [sum(c*comb(k, j)*(-a)**(k-j) for k, c in enumerate(coefs) if k>=j) for j in range(len(coefs))]

def prices(D, u):
    length = D**2*(D-1)
    half = length//2
    ramp = half//3
    y = min(u, length-u, ramp)
    assert 0<=u<=length
    return (1, u*(length-u), y*y*(3*ramp-2*y))

def packet(n, p, h, m):
    t = iv.log(n)
    depth = 4 - abs(t/h - 2*m)
    B = sum(((-1)**j * comb(8, j) * positive(depth-j)**7 for j in range(4)), iv.mpf(0))/5040
    assert B.a >= 0
    return 2*iv.log(p)*h*B/iv.sqrt(n)

def interval_overlaps(x, y):
    return x.a <= y.b and y.a <= x.b

def independent_clipped_continuum(D, out):
    # Independent smooth quadrature on the two nonempty log limbs; diagnostic only.
    from mpmath import mp
    with mp.workdps(75):
        h=mp.mpf(3)/5
        lower=mp.log(D**2)
        assert 16*h < lower < 17*h
        L=D**3-D**2
        R=L//6
        def integrand(t, name):
            x=4-abs(t/h-14)
            spline=sum((-1)**k*comb(8,k)*max(mp.mpf(0),x-k)**7 for k in range(4))/5040
            u=mp.exp(t)-D**2
            weight={'W0':1,'W1':u*(L-u),'FT1_1/3':u**2*(3*R-2*u)}[name]
            return 2*h*spline*mp.exp(t/2)*weight
        for name in WINDOWS:
            q=mp.quad(lambda t:integrand(t,name), [lower,17*h,18*h])
            low,high=out[name]['matched_C_raw_integer']
            assert low<=q*(1<<BITS)<=high

def chart(D, h, m, family, label):
    left0, right0 = (2*m-4)*h, (2*m+4)*h
    a, b = D**2, D**3
    flo, fhi = integer_floor(iv.exp(left0)), integer_floor(iv.exp(right0))
    lo, hi = max(a+1, flo+1), min(b, fhi)
    sample = powers(lo, hi)
    assert sample == alternate_powers(lo, hi)
    support = max(0, hi-lo+1)
    digest = sha256()
    counts = {k: 0 for k in ('negative', 'positive', 'ramified', 'exponent1', 'even_exponent', 'higher_odd_exponent')}
    sums = [[iv.mpf(0) for _ in range(9)] for _ in WINDOWS]
    sentinels = {sample[j][0] for j in (0, len(sample)//2, -1)} if sample else set()
    c0 = c_full(h, m, 0)
    wmax = prices(D, (b-a)//2)
    for n, p, e in sample:
        assert n == p**e and a < n <= b
        base = character(D, p)
        chi = base**e
        counts[{-1:'negative', 1:'positive', 0:'ramified'}[chi]] += 1
        counts['exponent1' if e==1 else 'even_exponent' if not e%2 else 'higher_odd_exponent'] += 1
        digest.update(f'{n},{p},{e},{chi}\n'.encode())
        value = packet(n, p, h, m)
        if n in sentinels:
            depth = iv.log(n)/h-2*m+4
            other = sum(((-1)**k*comb(8,k)*positive(depth-k)**7 for k in range(8)),iv.mpf(0))
            other *= 2*h*iv.log(p)/(5040*iv.sqrt(n))
            assert interval_overlaps(value,other)
        for sums_w, weight in zip(sums, prices(D, n-a)):
            z = value*weight
            sums_w[0] += z                    # unsigned
            if chi==1: sums_w[1] += z         # positive character prime powers
            if chi==0: sums_w[2] += z         # ramified
            sums_w[3] -= chi*z                # independent signed accumulation
            if e==1:
                sums_w[4] -= chi*z
                sums_w[6] += z
                if chi==1: sums_w[7] += z
                if chi==0: sums_w[8] += z
            else:
                sums_w[5] -= chi*z
    moments = []
    if support:
        assert hi-a < (b-a)//6                # only first polynomial ramp is used
        left = maximum(left0, iv.log(a))
        right = minimum(right0, iv.log(b))
        for j in range(4):
            clipped = c_cut(h, m, j, left, right)
            if flo>=a and fhi<b:
                full = c_full(h, m, j)
                assert interval_overlaps(clipped, full)
                clipped = full               # independent all-support transform
            moments.append(clipped)
    output = {}
    for name, raw, peak in zip(WINDOWS, sums, wmax):
        A, S, Z, M, base_only, higher, prime_A, prime_S, prime_Z = raw
        assert interval_overlaps(base_only,prime_A-2*prime_S-prime_Z)
        q = [a/c0 for a in raw]
        assert interval_overlaps(M, A-2*S-Z) and interval_overlaps(M, base_only+higher)
        delta = 1-M/c0
        assert interval_overlaps(delta, 1-q[0]+2*q[1]+q[2])
        Cw = sum((u*v for u,v in zip(offset_polynomial(D, name), moments)), iv.mpf(0))
        if support:
            assert Cw.a > 0
        output[name] = {
            'peak_integer': peak,
            'literal_prime_offset':{
                'A_S_Z_over_original_C':[ticks(x/c0) for x in (prime_A,prime_S,prime_Z)],
                'delta_original_C_raw_integer':ticks(1-base_only/c0),
                'delta_original_C_unit_peak':ticks(1-base_only/(peak*c0)),
                'delta_matched_continuum':ticks(1-base_only/Cw) if support else None,
                'matched_C_raw_integer':ticks(Cw),
            },
            'A_S_Z_over_original_C': [ticks(t) for t in q[:3]],
            'signed_m_over_original_C': ticks(q[3]),
            'delta_original_C_raw_integer': ticks(delta),
            'delta_original_C_unit_peak': ticks(1-q[3]/peak),
            'delta_matched_continuum': ticks(1-M/Cw) if support else None,
            'matched_C_raw_integer': ticks(Cw),
            'matched_C_over_original_C_unit_peak': ticks(Cw/(peak*c0)),
            'signed_higher_power_over_original_C': ticks(higher/c0),
        }
    if family=='extended_15':
        independent_clipped_continuum(D,output)
    return {'evidence_class':'CERTIFIED_FINITE', 'D':D,'m':m,'h_rule':label,'family':family,
            'exp_support_floor':[flo,fhi], 'physical_shell':[a,b],
            'integer_overlap':[lo,hi] if support else [], 'overlap_size':support,
            'power_counts':counts,'prime_power_records':len(sample),'records_sha256':digest.hexdigest(),
            'C_mov':ticks(c0),'windows':output}

def compute():
    rows = []
    for D in DS:
        for den in (8,6,5,4,3):
            rows.append(chart(D, iv.log(iv.log(D))/den, 7, 'archived_15', f'log(log(D))/{den}'))
    rows.append(chart(163, iv.mpf(3)/5, 7, 'extended_15', '3/5'))
    for D in DS:
        h = iv.mpf(1)/4096
        m = integer_floor(iv.log(D*D)/(2*h))+3
        rows.append(chart(D, h, m, 'shell_placed_fixed_spacing', '1/4096'))
    data={'evidence_class':'CERTIFIED_FINITE', 'bits':BITS, 'rows':rows}
    check(data)
    return data

def check(data):
    assert data['bits']==BITS and len(data['rows'])==43
    assert character(427,7)==0 and character(163,2)==-1
    assert powers(2,33)==alternate_powers(2,33)
    grid=data['rows'][:35]
    assert {(r['D'], r['h_rule']) for r in grid}=={(D,f'log(log(D))/{k}') for D in DS for k in (8,6,5,4,3)}
    for r in data['rows']:
        assert r['evidence_class']=='CERTIFIED_FINITE' and sum(r['power_counts'][k] for k in ('negative','positive','ramified'))==r['prime_power_records']
        if r['family']=='archived_15':
            assert r['m']==7 and r['exp_support_floor'][1] < r['D']**2 and r['overlap_size']==r['prime_power_records']==0
            assert all(w['delta_original_C_raw_integer']==[1<<BITS]*2 and w['delta_matched_continuum'] is None for w in r['windows'].values())
        else:
            assert r['prime_power_records']>0 and r['power_counts']['negative']>0 and r['power_counts']['positive']>0
            if r['family']=='shell_placed_fixed_spacing':
                assert r['D']**2<=r['exp_support_floor'][0] and r['exp_support_floor'][1]<r['D']**3
                assert r['windows']['W0']['delta_original_C_raw_integer']==r['windows']['W0']['delta_matched_continuum']
            assert all(w['matched_C_raw_integer'][0]>0 and w['delta_matched_continuum'] is not None for w in r['windows'].values())
        for w in r['windows'].values():
            prime = w['literal_prime_offset']
            assert prime['matched_C_raw_integer']==w['matched_C_raw_integer']
            if r['power_counts']['even_exponent']+r['power_counts']['higher_odd_exponent']==0:
                assert prime['delta_matched_continuum']==w['delta_matched_continuum']
                assert prime['delta_original_C_raw_integer']==w['delta_original_C_raw_integer']

def main():
    par=argparse.ArgumentParser();par.add_argument('--check',action='store_true');par.add_argument('--write',action='store_true'); args=par.parse_args()
    dest=HERE/'receipt.json'
    if args.check:
        check(json.loads(dest.read_bytes())); return
    data=compute()
    raw=json.dumps(data,sort_keys=True,separators=(',',':'))+'\n'
    if args.write:dest.write_text(raw)
    else:assert dest.read_text()==raw
    print('43 moving-edge shell intersections and weighted raw-character packets verified.')

if __name__=='__main__':main()
