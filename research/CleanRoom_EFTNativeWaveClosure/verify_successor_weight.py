#!/usr/bin/env python3
"""Price one signed K-bank at the successor square using integer exponent brackets."""
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
from math import prod

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_joint_prime_placement import (NEGATIVE_AXIS_TOP, NEGATIVE_MODULUS_FLOOR,
                                         NEGATIVE_PIVOT_TOP, XI, VAUGHAN_CUTS, interval)
from verify_newton_prefix_transfer import grid
from verify_ordered_prefix_frontier import DENSITY_SCALE, MESH, integer_power
from verify_paired_frontier_progress import anchor_for_shell
from verify_prime_source_phase import SCALE
from verify_reciprocal_short_axis_tail import rank_mass_bounds
from verify_rotor_extended_pairs import profile_from_flicker
from verify_stationary_shift_frontier import convolve_shifts, shift_axes
from verify_vaughan_factor_axes import cutoff, finite_gates, largest_axis
from verify_vaughan_first_owner_sign import signed_divisors
from verify_vaughan_type_two_carry import placed_axes

HERE = Path(__file__).resolve().parent
D = 1000
INNER = SCALE*SCALE


def ceil_ratio(x,y):
    return -(-x//y)


def quadrature(m):
    """Inward cells and outward cells, the same ordered three-source density."""
    assert m % D == 0
    unit = m//D
    lo,hi = (a[3] for a in rank_mass_bounds())
    flat, lifted = [0,0],[0,0]
    for i in range(80*unit,200*unit):
        # The diagonal t+alpha=1.002 cuts exactly one panel per column.
        j0 = 1002*unit-i
        assert j0-1 > 3*(i+1)
        for j in range(j0-1,995*unit):
            a = 0 if j < j0 else lo[j*MESH//(i+1)] * INNER // ((i+1)*(j+1)*DENSITY_SCALE)
            b = ceil_ratio(hi[ceil_ratio((j+1)*MESH,i)] * INNER, i*j*DENSITY_SCALE)
            assert 0 <= a <= b
            flat[0] += a
            flat[1] += b
            lifted[0] += a*D//(2*D-(i+j)//unit)
            lifted[1] += ceil_ratio(b*D,2*D-(i+j+2)//unit)
    def finish(a):
        return [a[0]//SCALE,ceil_ratio(a[1],SCALE)]
    return {'grid':m, 'flat_ticks':finish(flat), 'successor_ticks':finish(lifted)}


def floor_table(N):
    floors = []
    for i in range(D,1196):
        t = cutoff(N+1,Q(i,D))
        goal = integer_power(N+1,i)
        val = integer_power(t,D)
        assert val <= goal < integer_power(t+1,D)
        floors.append(t+int(val < goal))
    assert floors == sorted(floors) and floors[0] == N+1
    return floors


def measure(N,bank,old,replay):
    W,H,_,ruler,_ = anchor_for_shell(N)
    axes = shift_axes(N,H,ruler[0])
    cum = [0]
    for n in convolve_shifts(axes):
        cum.append(cum[-1]+n)
    den = H*cum[-1]*SCALE
    assert den == old['denominator'] == replay['denominator']
    gates,lower,accept = finite_gates(N)
    qlo,qhi,bcap,kfloor = (cutoff(N,t) for t in (XI,NEGATIVE_PIVOT_TOP,
                                                   NEGATIVE_AXIS_TOP,NEGATIVE_MODULUS_FLOOR))
    A,C = [cutoff(N,t) for t in VAUGHAN_CUTS]
    short = cutoff(N,Q(1,500))
    thresholds = floor_table(N)
    residual = defaultdict(Counter)
    prime = defaultdict(Counter)
    low = defaultdict(Counter)
    kinds = Counter()
    sample = None
    for x,raw in proper_flicker_rows(N,bank).items():
        if len(raw) < 4 or not any(qlo < p <= qhi for p in raw[:-3]):
            continue
        t = x-N*N
        w = cum[min(len(cum)-1,t)]-cum[min(len(cum)-1,max(0,t-H))]
        if not w:
            continue
        factors = profile_from_flicker(x,raw)
        for quad in combinations(raw,4):
            q,r,a,b = quad
            B = r*a*b
            K = q*B
            if not qlo < q <= qhi or B > bcap or K <= kfloor:
                continue
            idx = D + bisect_right(thresholds,K)-1
            assert D <= idx < 1195 and x == K*(x//K) and pulse(K,x)
            u = x//K
            rest = [(p,e-int(p in quad)) for p,e in factors if e > int(p in quad)]
            assert u == prod(integer_power(p,e) for p,e in rest)
            if len(rest) == 1 and rest[0][1] == 1:
                assert b < u <= N
                assert integer_power(u,2*D) <= integer_power(x,2*D-idx)
                j = idx+1
                assert (integer_power(x,2*D-j)*integer_power(N,2*j)
                        < integer_power(u,2*D)*integer_power(N+1,2*j))
                prime[idx][u] += w
                kinds['prime'] += 1
                if sample is None:
                    sample = {'x':x, 'W':W,'K':K,'grid':grid(x,W,K),'i':idx,'labels':list(quad)+[u]}
            for c,e in rest:
                if c <= C or e != 1 or pulse(c*c,x):
                    assert c < u
                    continue
                kinds['marked'] += 1
                fixed = largest_axis((*quad,c),gates[0],lower)[0]
                def hit(d):
                    return bool(placed_axes(N,B,q,d,c,gates,0)) or accept(fixed,K*c*d,owner_safe=True)
                if hit(A):
                    assert c < u
                    continue
                z = u//c
                digits = [p for p,e0 in rest if p != c]
                d0 = short if hit(short) else 0
                terms = signed_divisors(digits)
                # Count the placed lower interval even on the terminal unit.
                low[idx][c] += w*sum(sign for j,sign in terms if d0 < j <= A)
                if z == 1:
                    assert d0 == 0
                    continue
                s = -sum(sign for j,sign in terms if d0 < j <= A)
                assert s == sum(sign for j,sign in terms if j>A or j<=d0)
                residual[idx][c] += s*w
                kinds['signed_nonzero'] += int(s != 0)
    assert kinds['prime'] == old['rows']
    for i,counts in low.items():
        assert all(n + residual[i][c] == prime[i][c] for c,n in counts.items())
        assert set(prime[i]) <= set(counts)
    assert set(prime) <= set(low)
    check = replay['scores'][0]
    assert kinds['marked'] == check['counts']['outside']+check['counts']['supported']
    def amounts(group):
        pieces = [(i,interval(table)) for i,table in sorted(group.items())]
        total = [sum(v[j] for _,v in pieces) for j in (0,1)]
        weighted = [sum(Q(v[j]*D,2*D-i) for i,v in pieces) for j in (0,1)]
        return total,[weighted[0]//1,ceil_ratio(weighted[1],1)]
    flat,payment = amounts(prime)
    rawloss,loss = amounts(residual)
    _,placed = amounts(low)
    assert flat == old['bank_log_u_ticks']
    expected = [sum(check['signed_ticks'].get(name,[0,0])[j] for name in ('middle_lifted','far'))
                for j in (0,1)]
    assert rawloss == expected and 4*payment[1] <= old['removed_negative_magnitude_ticks'][0]
    def scaled(t):
        return [t[0]*SCALE//den,ceil_ratio(t[1]*SCALE,den)]
    rest = old['J_rest_ticks']
    balance = [4*loss[j]-rest[1-j] for j in (0,1)]
    full = [balance[j]+4*placed[j] for j in (0,1)]
    assert full[0] <= 4*payment[1]-rest[0] and 4*payment[0]-rest[1] <= full[1]
    return {'N':N,'example':sample,'profiles':kinds,'flat_prime_ticks':scaled(flat),
            'successor_prefix_ticks':scaled(placed),'retained_quarter_ticks':scaled([Q(z,4) for z in balance]),
            'combined_quarter_ticks':scaled([Q(z,4) for z in full]),
            'successor_prime_ticks':scaled(payment),'available_ticks':scaled(old['removed_negative_magnitude_ticks']),
            'flat_residual_ticks':scaled(rawloss),'successor_residual_ticks':scaled(loss),
            'paid_ticks':scaled([4*v for v in payment])}


def main():
    def read(name):
        raw = json.loads((HERE/(name+'_receipt.json')).read_text())
        assert raw['all_checks_ok']
        return raw
    old = read('joint_owner_budget')
    frames = read('newton_prefix_transfer')['frames']
    bank = source_bank(max(f['N'] for f in frames))
    integrals = [quadrature(m) for m in (1000,4000,8000)]
    last = integrals[-1]
    assert last['flat_ticks'][0] > Q(old['main_lower'])*SCALE
    assert last['successor_ticks'][0] > last['flat_ticks'][1]
    assert all(x['successor_ticks'][0] <= last['successor_ticks'][0] <= last['successor_ticks'][1]
               <= x['successor_ticks'][1] for x in integrals)
    gain, debit = Q(old['positive_subbank_lower']),Q(old['debit'])
    flat = Q(last['flat_ticks'][0],SCALE) + gain-debit*Q(499,2000)
    raised = Q(last['successor_ticks'][0],SCALE)+gain*Q(D,952)-debit/4
    measured = [measure(f['N'],bank,h,f) for f,h in zip(frames,old['measured'],strict=True)]
    native = {'prime_successor_brackets':sum(a['profiles']['prime'] for a in measured),
              'same_weight_signed_marks':sum(a['profiles']['marked'] for a in measured)}
    data = {'all_checks_ok':True,'native_operator_receipts':native,'scale':SCALE,'D':D,
            'integrals':integrals, 'measured':measured,'flat_joint_ticks':int(flat*SCALE),
            'successor_joint_ticks':int(raised*SCALE)}
    (HERE/'successor_weight_receipt.json').write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    print(integrals,native,int(flat*SCALE),int(raised*SCALE))
    for row in measured:
        print(row['N'],row['paid_ticks'],row['available_ticks'],row['flat_residual_ticks'],row['successor_residual_ticks'])


if __name__ == '__main__':
    main()
