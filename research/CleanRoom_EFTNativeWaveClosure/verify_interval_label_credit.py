#!/usr/bin/env python3
"""Disjoint lower panels and full prime-label checks of the owner interval."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, prod
from pathlib import Path
import json

from probe_native_wave_turnover import pulse
from verify_newton_prefix_transfer import grid
from verify_quintet_pair_reweight import proth_labels
from verify_quintet_physical_debit import log_ratio_bounds
from verify_reciprocal_phase_pair_carry import pair_level_range
from verify_reciprocal_signed_credit import improved_levels
from verify_vaughan_factor_axes import cutoff, subset_products
from verify_vaughan_first_owner_sign import signed_divisors
from verify_vaughan_type_two_carry import power_le

HERE = Path(__file__).resolve().parent
TICKS = 1_000_000_000_000_000_000
LEVELS = tuple(map(Q,('3','11/4','5/2','9/4','17/8')))
PAD = Q(1,10000)


def m(n):
    return Q(n,1000)


@lru_cache(maxsize=None)
def lowerlog(x,y):
    return log_ratio_bounds(Q(x),Q(y))[0]


@lru_cache(maxsize=None)
def before(B):
    return improved_levels(B,B)[0]-m(1)


@lru_cache(maxsize=None)
def after(P):
    return pair_level_range(P,P)[0]-m(1)


def slices(B0,B1,t0,t1):
    # The D trial fits both the continuous selector and its inward 1/1000 grid.
    b = m((B0*1000)//1)
    covered = m(((b+before(b))*1000)//1)-B1
    low = before(B1)-m(40)+PAD
    high = covered-m(2)-PAD
    head = max(m(20),m(40)-t0)
    for depth in LEVELS:
        g = min(high,after(B0+t0)-depth*head-PAD)
        if low < g:
            assert low+m(40)>before(B1) and g+m(2) < before(B0)
            assert g+depth*head < after(B0+t0)
            assert low>m(280) and high<m(410)
            yield low,g,head,depth
            low = g


def estimate(d,step):
    scale = 1000*d
    sums = {str(s):[0,0,0] for s in LEVELS}
    small = above = 0
    largest = None
    for i in range(959*d,995*d):
        b0,b1=Q(i,scale),Q(i+1,scale)
        for j in range(2*d,min(40*d,999*d-i-1)):
            t0,t1=Q(j,scale),Q(j+1,scale)
            assert b1+t1<=m(999)
            for g0,g1,h,s in slices(b0,b1,t0,t1):
                hi = min(m(319),b0+g0-m(999),(b0-g1)/2)
                assert b0-2*hi>=g1 and b0-2*hi>hi and b0+g0-hi>=m(999)
                terms = (b1-b0)*lowerlog(t1,t0)*(g1-g0)*2*lowerlog(s-1,1)/(s*h)
                for l in range(80,200,step):
                    q0,q1=m(l),m(l+step)
                    lo = max(q1,g1-q0)
                    if hi <= lo:
                        continue
                    assert 2*lo>=g1 and g0-q1>m(50) and b0+q0>m(1002)
                    price = terms*lowerlog(q1,q0)*lowerlog(hi,lo)*lowerlog(hi,lo)/(2*(b1-2*lo))
                    # One full tick of successor slack for all sufficiently large N.
                    floor = ((b0+q0)*1000)//1-1
                    inc = int(price*TICKS)
                    incw = int(price*TICKS*1000/(2000-floor))
                    row = sums[str(s)]
                    row[0] += 1
                    row[1] += inc
                    row[2] += incw
                    if t1<=m(20):
                        small += inc
                    else:
                        above += inc
                    if largest is None or inc>largest[0]:
                        largest = [inc, list(map(str,(b0,b1,t0,t1,g0,g1,h,s,q0,q1,lo,hi)))]
    total = [sum(a[j] for a in sums.values()) for j in range(3)]
    assert total[1] == small+above and above>small>0
    return {'grid':scale,'q_step_milli':step,'depth_totals':sums,'sum':total,
            'low_label_ticks':small,'above_square_ticks':above,'largest':largest}


def check(bits):
    assert sum(bits)==2000
    data = proth_labels(bits)
    q,r,a,b,c,*tail = [p for p,_ in data]
    B = r*a*b
    K = q*B
    z = prod(tail)
    x = K*c*z
    N = isqrt(x)
    W = 510510
    A,D = cutoff(N,m(40)), cutoff(N,m(2))
    assert N*N<x<=N*(N+2)
    assert q<r<a<b and c<r and pulse(c,x) and not pulse(c*c,x)
    assert not power_le(N,B,m(959)) and power_le(N,B,m(995))
    assert max(P for P in subset_products((q,r,a,b,c)) if power_le(N,P,m(999))) == B
    b0=m(bits[1]+bits[2]+bits[3])
    assert not power_le(N,B,b0-m(1)) and power_le(N,B,b0+m(1))
    assert power_le(N,q*c*D,m(before(b0-m(1))*1000//1-3))
    assert not power_le(N,q*c*A,m(before(b0+m(1))*1000//1+1))
    assert not power_le(N,B*A,m(999)) and not power_le(N,B*c,m(999))
    labels = sorted(set(tail))
    value = -sum(a for d,a in signed_divisors(labels) if D<d<=A)
    accepted,reads = [],[]
    for p in labels:
        if not D<p<=A or not power_le(N,B*p,m(999)):
            continue
        v = z//p
        clear = all(s*s>A and s*p>A for s in labels if pulse(s,v))
        reads.append([p,v,clear,grid(x,W,K*c*p)])
        if clear:
            t = bits[tail.index(p)+5]
            head = max(m(20),m(41-t))
            assert all(s>cutoff(N,head) for s in labels if pulse(s,v))
            assert not power_le(N,B*p,b0+m(t-2))
            assert power_le(N,q*c,m(bits[0]+bits[4]+1))
            assert after(b0+m(t-2)) > m(bits[0]+bits[4]+1)+Q(5,2)*head
            accepted.append(p)
    assert all(grid(x,W,K*c*p)[2:]==[z//p,0] for p in accepted)
    assert not accepted or value==sum(D<p<=A for p in labels)>=len(accepted)
    return {'N':N,'bits':bits,'data':data,'x':x,'W':W,'marks':reads,
            'qualifying':len(accepted),'interval_value':value}


def main():
    controls = [check(bits) for bits in ((151,206,226,550,171,16,680),
                (160,205,219,547,151,24,24,26,644),(151,206,226,550,171,16,23,657))]
    assert [s['qualifying'] for s in controls]==[1,2,0]
    panels = [estimate(1,10),estimate(2,5)]
    plan = json.loads((HERE/'successor_weight_receipt.json').read_text())
    assert plan['all_checks_ok'] and plan['scale']*1_000_000==TICKS
    _,flat,weighted = panels[-1]['sum']
    bounds = [plan['flat_joint_ticks']+flat//1_000_000,plan['successor_joint_ticks']+weighted//1_000_000]
    out = {'native_operator_receipts':{'label_profiles':len(controls),
           'cofactor_grid_reads':sum(len(c['marks']) for c in controls),
           'owner_interval_positive':sum(c['qualifying'] for c in controls)},
           'all_checks_ok':True,'scale':TICKS,'checks':controls,'lower_panels':panels,
           'joint_scale':plan['scale'],'joint_flat_and_weighted':bounds}
    (HERE/'interval_label_panels_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print([s['interval_value'] for s in controls],panels[-1],bounds)


if __name__ == '__main__':
    main()
