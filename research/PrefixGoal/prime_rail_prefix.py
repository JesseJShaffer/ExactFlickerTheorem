"""Replay the three-family Riesz rail, its integer anchor gate and its Fourier amplitude bound."""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from heapq import merge
from itertools import groupby
from math import ceil, factorial, floor, isqrt
from pathlib import Path
import json

import gmpy2 as mp
import numpy as np

from annular_lower_bound import ln
from rail_physical_sources import (
    WAVE, division_profile, lifted_powers, mobius_at, prime_addresses, prime_prefix,
)

HERE = Path(__file__).resolve().parent
SCALE = 1 << 52
MILLION = 10**6


def rail(n):
    return {1: 2, 5: 1, 11: 1}.get(n % 12, 0)


def log_integer(n):
    # The surrounding MPFR context rounds correctly to nearest. Adjacent binary
    # floats enclose the exact log even when the rounded value is exact.
    v = mp.log(n)
    return int(mp.floor(mp.next_below(v)*SCALE)), int(mp.ceil(mp.next_above(v)*SCALE))


def amplitude():
    raw = (HERE / "signed_lobe_packet.json").read_bytes()
    families = {}
    total = Q(0)
    reciprocal_total = Q(0)
    for name, rows in json.loads(raw)["moments"].items():
        central_lo, central_hi, err = rows[0]
        assert central_lo > err
        b = [(Q(v-e, factorial(k)*(central_hi+err)), Q(w+e, factorial(k)*(central_lo-err)))
             for k,(v,w,e) in enumerate(rows[:4])]
        (x,X),(y,Y),(_,Z) = b[1:]
        p2lo = x*x-2*Y
        p3hi = X**3-3*x*y+3*Z
        assert p2lo > 0 and p3hi > 0
        cap = 2*(X-Q(3,4)*p2lo+Q(9,16)*p3hi)
        families[name] = ceil(cap*MILLION)
        total += cap if name == "xi" else cap/2
        reciprocal_total += 2*X if name == "xi" else X
    assert total < Q(286,1000) < ln(Q(4,3))[0]
    assert 3*reciprocal_total/2 < Q(1,2)
    return dict(input_sha256=sha256(raw).hexdigest(), family_upper_e6=families,
                combined_upper_e6=ceil(total*MILLION), inverse_squares_upper_e6=ceil(reciprocal_total*MILLION),
                log_gap_lower_e6=floor((ln(Q(4,3))[0]-total)*MILLION))


def events(limit):
    prime_rows = ((p, p, 1) for p in prime_prefix(limit))
    powers = lifted_powers(limit, prime_prefix(isqrt(limit)))
    return merge(prime_rows, sorted(powers))


def rational_log1p(n):
    x = Q(1,n)
    partial = sum((-1)**(k+1)*x**k/k for k in range(1,8))
    return partial-x**8/8, partial


def sqrt_band(n):
    u = isqrt(n << 96)
    return Q(u,2**48),Q(u+1,2**48)


def normalized_bounds(lo, hi, n):
    a,b = sqrt_band(n)
    endpoints = (lo/(n*a),lo/(n*b),hi/(n*a),hi/(n*b))
    return [floor(MILLION*min(endpoints)),ceil(MILLION*max(endpoints))]


def anchor_gate(n, low, high):
    # low,high enclose the unnormalized integrated prime sum in 2^-52 units.
    scale = n*isqrt(n)
    c,C = ln(Q(4,3))
    a,A = rational_log1p(n)
    exponent = n**3//2
    assert n % 2 == 0
    lo = Q(low,SCALE)+scale*c-exponent*A
    hi = Q(high,SCALE)+scale*C-exponent*a
    assert lo>0 or hi<0
    return dict(n=n, strict_pass=lo>0, integer_log_margin_e6=normalized_bounds(lo,hi,n),
                physical_deficit_e6=normalized_bounds(Q(n*n,2)-Q(high,SCALE),Q(n*n,2)-Q(low,SCALE),n))


def controls():
    # Validate source identity, clipping and chord extrema by independent finite arithmetic.
    def chi4(n): return (0,1,0,-1)[n%4]
    def chi12(n): return {1:1,11:1,5:-1,7:-1}.get(n%12,0)
    for n in range(1,421):
        unit = n%2 != 0 and n%3 != 0
        assert 2*rail(n)==int(unit)*(2+chi4(n)+chi12(n))
        for k in range(1,9):
            assert rail(n**k)==(rail(n) if k%2 or not unit else 2)
    for i in range(-8,25):
        u = Q(i,16)
        for j in range(17):
            v=Q(j,16)
            gap=(1-v)*max(0,-u)+v*max(0,1-u)-max(0,v-u)
            assert gap==max(0,min(v*(1-u),(1-v)*u)) and gap<=v*(1-v)
    for n in (4,12,20,24):
        product=1
        low=high=0
        for a,p,_ in events(n):
            b,B=log_integer(p)
            k=(n-a)*rail(a)
            product*=p**k
            low+=k*b
            high+=k*B
        k=n**3//2
        exact=product*4**(n*isqrt(n))*n**k > 3**(n*isqrt(n))*(n+1)**k
        assert exact==anchor_gate(n,low,high)["strict_pass"]
    return dict(unit_residues=420, depths=8, chord_points=33*17, integer_controls=[4,12,20,24])


def sweep():
    anchors = [WAVE*m**4 for m in range(1,13)]
    bound = anchors[-1]
    stream = merge(events(bound),((a,0,0) for a in anchors))
    sums = [0]*4
    rows, counts, witness = [],Counter(),{}
    lower_log,upper_log=ln(Q(4,3))
    c,C=floor(lower_log*SCALE),ceil(upper_log*SCALE)
    undecided=0
    failures=0
    last_failure=None
    checkpoints=0
    worst_n,worst_def=1,0
    for n, batch in groupby(stream, key=lambda t:t[0]):
        entries=list(batch)
        low, high = n*sums[0]-sums[2], n*sums[1]-sums[3]
        if any(p==0 for _,p,_ in entries):
            rows.append(anchor_gate(n,low,high))
        if rail(n)>0 or any(p==0 for _,p,_ in entries):
            if n>=WAVE:
                checkpoints+=1
                deficit=n*n*SCALE-2*low
                optimistic=n*n*SCALE-2*high
                if deficit>0 and deficit**2*worst_n**3>worst_def**2*n**3:
                    worst_n,worst_def=n,deficit
                if optimistic>0 and optimistic**2>4*C*C*n**3:
                    failures+=1
                    last_failure=n
                elif deficit>0 and deficit**2>=4*c*c*n**3:
                    undecided+=1
        for _,p,d in entries:
            if not p:
                continue
            w=rail(n)
            counts[(n%12,d)]+=1
            group=(n%12, 'prime' if d==1 else ('even' if d%2==0 else 'odd'))
            if group not in witness:
                witness[group]=[n,n//WAVE,n%WAVE,p,n//p,n%p,d,w]
            if w:
                b,B=log_integer(p)
                sums[0]+=w*b
                sums[1]+=w*B
                sums[2]+=n*w*b
                sums[3]+=n*w*B
    assert undecided==0
    # Read every factor independently, including prime powers on the zero rail.
    test=anchors[0]
    eventmap={n:(p,d) for n,p,d in events(test)}
    direct={}
    for n in range(2,test+1):
        profile=list(division_profile(n))
        if len(profile)==1:
            direct[n]=profile[0]
    assert direct==eventmap
    return dict(anchors=rows,limit=bound,depth_counts={f"{r}/{d}":c for (r,d),c in sorted(counts.items())},
                waveform_examples={f"{r}/{d}":row for (r,d),row in sorted(witness.items())},
                inactive_mixed_integers=bound-1-sum(counts.values()), continuous_checkpoints=checkpoints,
                failed_checkpoints=failures,last_failed_checkpoint=last_failure,undecided=undecided,
                worst_location_by_outward_deficit=worst_n,
                worst_normalized_deficit_upper_e6=normalized_bounds(0,Q(worst_def,2*SCALE),worst_n)[1])


def extended_anchors():
    """Clip the square-onset wave at each endpoint and accumulate directed logarithms."""
    anchors = [WAVE*m**4 for m in range(1,40)]
    limit = 2**30
    first_continuous = 2**16
    mesh = [first_continuous]
    while mesh[-1]<limit:
        a=mesh[-1]
        mesh.append(min(limit,a+isqrt(isqrt(a**3))//8))
    targets = sorted(set(anchors) | set(mesh))
    primes = list(prime_prefix(isqrt(limit)))
    bits, fixed = 16, 1<<19
    bins = 1<<bits
    def logbox(j):
        v = mp.log(mp.mpfr(1)+mp.mpfr(j)/bins)
        return int(mp.floor(mp.next_below(v)*fixed)), int(mp.ceil(mp.next_above(v)*fixed))
    log_lo,log_hi = (np.asarray(c,dtype=np.int64) for c in zip(*(logbox(j) for j in range(bins+1))))
    log2hi = int(log_hi[-1])
    two_lo,two_hi=log_integer(2)
    weights = np.array([rail(r) for r in range(12)],dtype=np.int64)
    prime_count = 0
    l,L,k,K = 0,0,0,0
    anchors_out=[]
    start=2
    for target in targets:
        while start<=target:
            e=start.bit_length()-1
            end=min(target+1,1<<(e+1),start+(1<<19))
            prime=prime_addresses(start,end).astype(np.int64)
            w=weights[prime%12]
            slots=(prime<<bits)//(1<<e)-bins
            lower=((e*two_lo*fixed)//SCALE+log_lo[slots])*w
            upper=(ceil(Q(e*two_hi*fixed,SCALE))+log_hi[slots+1])*w
            # Even with every address occupied, the two offset sums fit int64.
            assert 2*(e+1)*(log2hi+2)*(end-start)**2 < 2**63
            A,B=int(lower.sum()),int(upper.sum())
            l+=A; L+=B
            k+=start*A+int(np.dot(prime-start,lower))
            K+=start*B+int(np.dot(prime-start,upper))
            prime_count+=len(prime)
            start=end
        anchors_out.append([target,l,L,k,K])
    by_depth = [[] for _ in targets]
    for p in primes:
        pl,ph=log_integer(p)
        n=p*p
        while n<=limit:
            by_depth[bisect_left(targets,n)].append((n,rail(n)*pl,rail(n)*ph))
            n*=p
    power_count=sum(map(len,by_depth))
    low=high=moment_low=moment_high=0
    checks=[]
    previous=None
    certified=0
    worst=None
    c,C = ln(Q(4,3))
    for (n,l,L,k,K),depths in zip(anchors_out,by_depth,strict=True):
        for a,pl,ph in depths:
            low+=pl; high+=ph; moment_low+=a*pl; moment_high+=a*ph
        phi=(n*l-k)*(SCALE//fixed)+n*low-moment_low
        if n in anchors:
            checks.append(anchor_gate(n,phi,(n*L-K)*(SCALE//fixed)+n*high-moment_high))
        if n>=first_continuous:
            # The lower c multiplies the nonnegative factor sqrt(n)-1.
            margin=Q(phi,SCALE)-Q(n*n,2)+n*c*(sqrt_band(n)[0]-1)
            upper_mass=L*(SCALE//fixed)+high
            if previous:
                a,old_margin,old_mass=previous
                debit=Q((n-a)*(upper_mass-old_mass),4*SCALE)
                spare=min(old_margin,margin)-debit
                assert spare>0
                certified+=1
                safe=floor(MILLION*spare/(n*sqrt_band(n)[1]))
                if worst is None or safe<worst[0]: worst=[safe,a,n]
            previous=(n,margin,upper_mass)
    assert [i+1 for i,row in enumerate(checks) if not row['strict_pass']]==[1,2]
    logbase=ln(Q(4,3))
    gap=logbase[0]-Q(285942,MILLION)
    transition=2**30
    assert gap*isqrt(transition)>Q(5,2)*ln(Q(transition))[1]+4+logbase[1]
    assert gap*isqrt(transition)>5 and anchors[-1]<transition<=WAVE*40**4
    return dict(anchors=checks,limit=limit,primes=prime_count,higher_powers=power_count,
                continuous_range=[first_continuous,limit],certified_cells=certified,tightest_cell=worst,
                analytic_transition=transition,first_analytic_multiplier=40)


def small_even_gates(end, *, include_sites=False):
    """Check the exact integer comparison on every even input before the continuous cover."""
    c,C=ln(Q(4,3))
    c,C=floor(SCALE*c),ceil(SCALE*C)
    stream=iter(events(end))
    event=next(stream,None)
    mass=mass_hi=moment=moment_hi=0
    failures=[]
    refined=0
    boundary=[]
    for n in range(2,end+1,2):
        while event and event[0]<=n:
            a,p,_=event
            l,u=log_integer(p)
            w=rail(a)
            mass+=w*l; mass_hi+=w*u; moment+=a*w*l; moment_hi+=a*w*u
            event=next(stream,None)
        lo,hi=n*mass-moment,n*mass_hi-moment_hi
        h=n*isqrt(n)
        # n^2/2-n/4 <= k log(1+1/n) <= n^2/2-n/4+1/6.
        baseline=(6*n*n-3*n)*SCALE
        if 12*(lo+h*c)>baseline+2*SCALE: passed=True
        elif 12*(hi+h*C)<baseline: passed=False
        else:
            passed=anchor_gate(n,lo,hi)['strict_pass']
            refined+=1
        if not passed:
            failures.append(n)
            boundary=[(n,lo,hi)]
        elif len(boundary)==1:
            boundary.append((n,lo,hi))
    result = dict(count=end//2,failed=len(failures),last_failure=failures[-1],
                  last_ten=failures[-10:],refined=refined,boundary=[anchor_gate(*row) for row in boundary])
    if include_sites:
        result["failed_sites"] = failures
    return result


def quotient_replay(anchors):
    """Invert the divisor rows directly, without a destination prime or prime-power list."""
    limit=anchors[-1]
    mu=[0]+[mobius_at(m) for m in range(1,limit+1)]
    assert set(mu)=={-1,0,1}
    def blocks(n):
        first=1
        while first<=n:
            q=n//first
            last=n//q
            yield first,last,q
            first=last+1
    needed={q for n in anchors for _,_,q in blocks(n)}
    partial=[[0]*4 for _ in range(12)]
    snapshots={}
    for j in range(1,limit+1):
        if j%2 and j%3:
            lo,hi=log_integer(j) if j>1 else (0,0)
            row=partial[j%12]
            row[0]+=lo; row[1]+=hi; row[2]+=j*lo; row[3]+=j*hi
        if j in needed:
            snapshots[j]=[r.copy() for r in partial]
    audits=[]
    for n in anchors:
        lo=hi=groups=0
        for first,last,q in blocks(n):
            groups+=1
            for r in (1,5,7,11):
                m0=first+(r-first)%12
                values=mu[m0:last+1:12]
                count=sum(values)
                mass=sum(m*s for m,s in zip(range(m0,last+1,12),values))
                for d in (1,5,7,11):
                    w=rail(r*d)
                    A,B,C,D=snapshots[q][d]
                    a,b=n*count*w,-mass*w
                    lo+=min(a*A,a*B)+min(b*C,b*D)
                    hi+=max(a*A,a*B)+max(b*C,b*D)
        gate=anchor_gate(n,lo,hi)
        audits.append(dict(n=n,quotient_blocks=groups,strict_pass=gate['strict_pass'],
                           physical_deficit_e6=gate['physical_deficit_e6']))
    return audits


def main():
    if not __debug__: raise ValueError("Enable assertions")
    with mp.context(precision=128, round=mp.RoundToNearest):
        out=dict(amplitude=amplitude(),controls=controls(),physical=sweep(),wide=extended_anchors())
        out['small_even']=small_even_gates(out['wide']['continuous_range'][0])
        out['quotient']=quotient_replay([row['n'] for row in out['physical']['anchors'][:5]])
        for q,p in zip(out['quotient'],out['physical']['anchors']):
            assert q['strict_pass']==p['strict_pass']
            assert max(q['physical_deficit_e6'][0],p['physical_deficit_e6'][0])<=min(
                q['physical_deficit_e6'][1],p['physical_deficit_e6'][1])
        for row,coarse in zip(out['physical']['anchors'],out['wide']['anchors']):
            assert coarse['physical_deficit_e6'][0]<=row['physical_deficit_e6'][0]
            assert row['physical_deficit_e6'][1]<=coarse['physical_deficit_e6'][1]
    print(json.dumps(out,sort_keys=True,separators=(",",":")))


if __name__=="__main__":
    main()
