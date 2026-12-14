#!/usr/bin/env python3
"""Check an owner credit on the complement of the supported initial interval."""
from fractions import Fraction as Q
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_newton_prefix_transfer import grid
from verify_quintet_pair_reweight import proth_labels
from verify_quintet_physical_debit import log_ratio_bounds
from verify_reciprocal_phase_pair_carry import PAIRS, LINES, attached_level
from verify_reciprocal_signed_credit import improved_levels
from verify_vaughan_factor_axes import cutoff, logarithms, subset_products
from verify_vaughan_first_owner_sign import signed_divisors
from verify_vaughan_type_two_carry import power_le

HERE = Path(__file__).resolve().parent
SCALE = 1_000_000_000_000_000_000
WORD = 'BAAABABAAB'
BITS = (150,199,215,524,154,22,36,700)


def milli(i):
    return Q(i,1000)


def band_control():
    assert 993-24-40 == 929 and 999-20-20 == 959
    assert 929-225+298 > 999 and 2*191 > 310
    assert 929+120 > 1002 and 929-2*225 > 225
    assert 310-120 < 191 and 298-189 > 50
    assert 929+109 > 999
    assert 298+40 > 297 and 929+298+40 > 997 + Q(999,4)
    # The previous fixed-subset test excludes this whole continuous panel.
    old_ceiling = improved_levels(milli(929),milli(959))[1]-milli(1)
    assert old_ceiling < milli(338)
    floor = improved_levels(milli(929),milli(959))[0]-milli(1)
    assert floor > milli(305+2)
    assert 2 < 20 and 2 < 40
    assert PAIRS[WORD] == (Q(81,200), Q(13,25))
    line = LINES[WORD]
    assert line[1] > 0
    available = attached_level(milli(993),line)-milli(1)
    assert available > milli(310+72)
    # Integrate q, the ordered pair r,a, then b, the mark c and the two new labels.
    def lr(hi,lo):
        return log_ratio_bounds(Q(hi),Q(lo))
    room = lr(189,120)[0]*lr(225,191)[0]*lr(225,191)[0]/2
    room *= Q(6,577)*Q(12,1000)
    owner = (lr(2,1)[0]*lr(2,1)[0]-lr(40,24)[1]*lr(40,24)[1])/2
    density = 2*lr(2,1)[0]/milli(72)
    credit = room*owner*density
    # A single p cannot earn the extra credit once for each larger s.
    # Below the head, s is unique. Above it at most 31 distinct labels compete.
    assert 929+298+20+32*24 > 2000
    unique = lr(24,20)[0]*lr(24,20)[0]/2
    shared = lr(24,20)[0]*lr(40,24)[0]
    lifted = credit + room*density*Q(7,12)*(unique+shared/31)
    assert lifted > credit > 0
    return {'attached_before_max':str(old_ceiling), 'classical_power_axis_min':str(available),
            'classical_word':WORD, 'positive_reserve':str(available-milli(382)),
            'reciprocal_bank_times_c_lower_ticks':int(room*SCALE),
            'singleton_density_ticks':int(owner*SCALE), 'credit_lower_ticks':int(credit*SCALE),
            'prefix_floor':str(floor), 'lifted_lower_ticks':int(lifted*SCALE)}


def controlled(scale):
    data = proth_labels([b*scale for b in BITS])
    values = [t for t,_ in data]
    q,r,a,b,c,p,s,v = values
    B = r*a*b
    P = B*p*s
    M = q*c*P
    x = M*v
    N = isqrt(x)
    assert N*N < x <= N*(N+2)
    assert all(x % (t*t) and pulse(t,x) for t in values)
    for t,lo,hi in ((q,120,189),(r,191,225),(a,191,225),(q*c,298,310),
                    (B,929,959),(p,20,24),(s,24,40),(P,993,999)):
        assert not power_le(N,t,milli(lo)) and power_le(N,t,milli(hi))
    assert q < r < a < b and p < s < v
    A = cutoff(N,milli(40))
    z = p*s*v
    assert p*p > A and p*s > A and s <= A and v > A
    assert A <= N and not power_le(N,A,milli(39))
    # Fixed long-factor ablation, with the exact 32-position subset test.
    subset = subset_products((q,r,a,b,c))
    assert max(t for t in subset if power_le(N,t,milli(999))) == B
    assert not power_le(N,q*c*A,milli(337))
    assert not power_le(N,q*c*B*A,Q(997,1000)+Q(999,4000))
    assert not power_le(N,B*c,milli(999)) and not power_le(N,q*c,milli(297))
    # The new grouping takes both source labels and the available mask level.
    mask = cutoff(N,milli(72))
    assert power_le(N,q*c*mask,milli(382))
    assert not power_le(N,q*c*mask,milli(297))
    assert not power_le(N,P*q*c*mask,Q(997,1000)+Q(999,4000))
    assert mask > 1 and not pulse(mask, v)
    score = sum(sgn for d,sgn in signed_divisors((p,s,v)) if A < d)
    assert score == sum(t <= A for t in (p,s,v))-1 == 1
    D = cutoff(N,milli(2))
    assert D < p and power_le(N,q*c,milli(305)) and power_le(N,q*c*D,milli(307))
    lifted = -sum(sgn for d,sgn in signed_divisors((p,s,v)) if D < d <= A)
    assert lifted == score + 1 == 2
    # Holding the long factor fixed and moving a single step toggles the full mark.
    W = 510510
    before = grid(x-P,W,P)
    on = grid(x,W,M)
    assert pulse(P,x-P) and pulse(M,x-P) == 0 and (x-P)%M == M-P
    assert on[2] == v and on[3] == 0 and before[2] == v*q*c-1
    ruler, ex = logarithms(N)
    assert ex(P)[0] > milli(993) and ex(q*c*mask)[1] < milli(382)
    return {'scale_multiple':scale, 'N':N, 'flog_factorial_slot':ruler, 'proth':data,
            'x':x, 'T':A, 'z':z, 'W':W, 'fixed_axis_max':B,
            'new_long_axis':P, 'short_before_mask':q*c, 'mask_room':mask,
            'first_owner':p, 'singleton':s, 'score':score,'D':D,'lifted_score':lifted,
            'before_tuple_at_P':before, 'fired_tuple_at_M':on}


def overlap_case():
    # Two labels match the same owner. The first-owner bonus belongs to the row.
    bits = (150,199,215,524,154,22,35,36,665)
    data = proth_labels(bits)
    q,r,a,b,c,p,s,t,v = [x for x,_ in data]
    N = isqrt(q*r*a*b*c*p*s*t*v)
    B = r*a*b
    assert power_le(N,p,milli(24)) and not power_le(N,p,milli(20))
    assert power_le(N,q*c,milli(305)) and not power_le(N,q*c,milli(298))
    assert all(not power_le(N,y,milli(24)) for y in (s,t,v))
    assert all(not power_le(N,B*p*y,milli(993)) and power_le(N,B*p*y,milli(999))
               for y in (s,t))
    A,D = cutoff(N,milli(40)),cutoff(N,milli(2))
    assert D < p < s < t <= A < p*p and A < v
    lifted = -sum(sign for d,sign in signed_divisors((p,s,t,v)) if D < d <= A)
    assert 32*2 <= 31*lifted and lifted == 3 < 2*2
    return {'N':N,'proth':data,'eligible_singletons':2,'lifted':lifted,'unadjusted':4}


def main():
    band = band_control()
    controls = [controlled(n) for n in (1,2)]
    out = {'all_checks_ok':True, 'scale':SCALE, 'outward_arithmetic':band,
           'physical_controls':controls,'owner_overlap':overlap_case(), 'native_operator_receipts':{
               'fixed_versus_new_axis':32*len(controls),
               'full_profile_pulses':sum(len(row['proth']) for row in controls),
               'vaughan_above_square_exact':sum(row['score'] for row in controls)}}
    (HERE/'exterior_owner_credit_receipt.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
    print(band)


if __name__ == '__main__':
    main()
