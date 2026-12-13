#!/usr/bin/env python3
"""Join the two disjoint debits with the actual marked negative bank."""
from collections import Counter
from fractions import Fraction as Q
import hashlib
import json
from math import prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_joint_prime_placement import (NEGATIVE_AXIS_TOP, NEGATIVE_MODULUS_FLOOR,
                                         NEGATIVE_PIVOT_TOP, XI, interval)
from verify_newton_prefix_transfer import grid
from verify_ordered_prefix_frontier import integer_power
from verify_paired_frontier_progress import anchor_for_shell
from verify_prime_source_phase import SCALE
from verify_reciprocal_least_pair_balance import paired_faces
from verify_stationary_shift_frontier import address_weight
from verify_vaughan_factor_axes import cutoff

HERE = Path(__file__).resolve().parent


def main():
    inputs = {}
    def receipt(name):
        data = (HERE/(name+'_receipt.json')).read_bytes()
        inputs[name] = hashlib.sha256(data).hexdigest()
        result = json.loads(data)
        assert result['all_checks_ok']
        return result

    directed = receipt('quintet_pair_reweight')
    owner = receipt('exterior_owner_credit')
    new = receipt('newton_prefix_transfer')
    old = receipt('joint_prime_placement')
    paired = receipt('reciprocal_least_pair_balance')
    assert {d['scale'] for d in (directed, new, old, paired)} == {SCALE}
    debit = Q(directed['sufficient_debit_ticks'], SCALE)
    mean = Q(old['type_one_main']['lower_ticks'], SCALE)
    gain = Q(owner['outward_arithmetic']['lifted_lower_ticks'], owner['scale'])
    # At each shell keep the N+1 correction in the physical test.
    factor = 4/(2-NEGATIVE_MODULUS_FLOOR)
    sufficient = mean + gain - debit/factor
    rt = paired['pivot_exponents'].index(str(XI))
    bank = source_bank(max(f['N'] for f in new['frames']))
    measured = []
    for f,g,h in zip(new['frames'],old['shells'],paired['shells'],strict=True):
        N = f['N']
        W,H,_,ruler,_ = anchor_for_shell(N)
        assert N == g['N'] == h['N'] and W == f['W'] == g['W'] == h['W']
        assert H == f['H'] == g['H'] == h['H']
        den = f['denominator']
        assert den == g['denominator'] == h['normalized_denominator']
        # Reconstruct the signed carrier independently from its five proper labels.
        from verify_stationary_shift_frontier import shift_axes
        axes = shift_axes(N,H,ruler[0])
        qlo,qhi,bcap,kfloor = (cutoff(N,t) for t in (XI,NEGATIVE_PIVOT_TOP,
                                                        NEGATIVE_AXIS_TOP,NEGATIVE_MODULUS_FLOOR))
        parts, terminal = Counter(), Counter()
        count = exact_factor = 0
        placed = None
        for x,raw in proper_flicker_rows(N,bank).items():
            if len(raw) != 5 or prod(raw) != x:
                continue
            q,r,a,b,u = raw
            B = r*a*b
            K = q*B
            if not qlo < q <= qhi or B > bcap or K <= kfloor:
                continue
            w = address_weight(x,N*N,H,axes)
            if not w:
                continue
            assert pulse(K,x) and x//K == u and b < u <= N
            assert [s for d,e,j,k,s in paired_faces(N,raw) if s] == [-2]
            assert x > u*u
            exact_factor += int(integer_power(u,1000) <= integer_power(x,499))
            for t in raw:
                parts[t] += 2*w
            terminal[u] += w
            count += 1
            if placed is None:
                placed = {'x':x,'labels':raw,'divisor':K,'K_grid':grid(x,W,K),'log_weight':w}
        assert count == f['scores'][0]['counts']['z_unit'] == g['counts']['type_one_prime_rows']
        joint = h['retained_ticks_for_pivot_cuts'][rt]
        credit = interval(parts)
        bank_log = interval(terminal)
        assert credit[0] >= 4*bank_log[1]
        rest = [joint[i]+credit[i] for i in range(2)]
        measured.append({'N':N,'denominator':den,'rows':count, 'placement':placed,
                         'finite_stronger_factor_checks':exact_factor,
                         'J_ret_ticks':joint, 'bank_log_u_ticks':bank_log,
                         'removed_negative_magnitude_ticks':credit, 'J_rest_ticks':rest})
    # Factorial-block support alone cannot justify the old schedule with a larger kappa.
    controls = []
    for kappa in (Q(1,1250),Q(3,100),Q(1,20),Q(2,25)):
        for h in (1,2,3,7):
            theta = kappa/(4*h+2)
            controls.append({'kappa':str(kappa),'h':h, 'largest_theta':str(theta),
                             'reserve_left':str(Q(1,1000)-kappa-theta-Q(1,10000)),
                             'prefix_error_exponent':str(kappa+theta+Q(1,10000)-Q(1,25)),
                             'old_tail_constants_applicable': h >= 7})
    out = {'all_checks_ok':True,'native_operator_receipts':{'bank_unit_recovery':sum(f['rows'] for f in measured),
           'least_pair_shadow_fold':sum(f['finite_stronger_factor_checks'] for f in measured),
           'vaughan_support_controls':len(controls)}, 'inputs':inputs,
           'old_support_sensitivity':controls,'measured':measured,'asymptotic_ratio_lower':str(factor),
           'debit':str(debit),'main_lower':str(mean),'positive_subbank_lower':str(gain),
           'sufficient_constant':str(sufficient),'sufficient_floor_ticks':int(sufficient*SCALE),'scale':SCALE}
    (HERE/'joint_owner_budget_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print(out['native_operator_receipts'],out['sufficient_floor_ticks'])
    for s in measured:
        print(s['N'], s['rows'], s['finite_stronger_factor_checks'],
              [s[name][0]*SCALE//s['denominator'] for name in
               ('J_ret_ticks','removed_negative_magnitude_ticks','J_rest_ticks')])


if __name__ == '__main__':
    main()
