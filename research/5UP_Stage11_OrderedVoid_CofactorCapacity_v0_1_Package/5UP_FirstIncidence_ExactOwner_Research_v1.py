#!/usr/bin/env python3
"""5UP first-incidence research v1: exact OMC owner counts + predictive diagnostics.

Finite-window reference research; no claim of world-scale exhaustive certification.
Algorithm separates: (1) model forecast, (2) finite LPF-owner exclusion,
(3) optional independently replayed prime witnesses.
No external packages or network access are required.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
from bisect import bisect_left, bisect_right
from collections import defaultdict
from pathlib import Path
from statistics import mean

U30 = (1, 7, 11, 13, 17, 19, 23, 29)
U30_TO_BIT = {r:i for i,r in enumerate(U30)}


def bootstrap_210():
    W, residues, ps = 2, [1], [2]
    for _ in range(3):
        q = residues[1] if len(residues) > 1 else W + 1
        inv = pow(W, -1, q)
        residues = sorted(a + j*W for a in residues for j in range(q)
                          if j != (-a*inv) % q)
        W *= q
        ps.append(q)
    small = [u for u in residues if 1 < u < 20]
    nonprimes = {p*q for i,p in enumerate(small) for q in small[i:] if p*q < W}
    ps.extend(u for u in residues if u > 1 and u not in nonprimes)
    return W, residues, ps


def wave_primes_through(limit: int) -> list[int]:
    """The project's P(n+1) / 210-wheel recursive zero-fiber prime generator."""
    W, residues, boot = bootstrap_210()
    if limit < W:
        return [p for p in boot if p <= limit]
    owners = [p for p in wave_primes_through(math.isqrt(limit)) if p > 7]
    nwaves = limit // W
    rails = [bytearray(nwaves + 1) for _ in residues]
    for q in owners:
        inv = pow(W, -1, q)
        for ri, u in enumerate(residues):
            first_wave = max(1, (q*q - u + W - 1)//W)
            phase = (-u*inv) % q
            first_wave += (phase - first_wave) % q
            if first_wave <= nwaves:
                count = (nwaves - first_wave)//q + 1
                rails[ri][first_wave : nwaves + 1 : q] = b'\x01' * count
    out = [p for p in boot if p <= limit]
    for wave in range(1, nwaves + 1):
        base = W*wave
        for ri, u in enumerate(residues):
            n = base+u
            if n <= limit and not rails[ri][wave]:
                out.append(n)
    return out


def prefix(seq):
    ans = [0]
    for x in seq:
        ans.append(ans[-1] + x)
    return ans


def odd_multiples_indices(q, odd_lo, odd_hi):
    """Indices of proper odd multiples of odd prime q starting at q^2."""
    first = max(q*q, ((odd_lo + q - 1)//q)*q)
    if first % 2 == 0:
        first += q
    if first > odd_hi:
        return range(0)
    return range((first-odd_lo)//2, (odd_hi-odd_lo)//2+1, q)


def analyze_window(lo: int, hi: int, target_gap: int, small_cutoff: int,
                   owner_cap: int | None = None, verify: bool = True) -> dict:
    if lo < 3 or hi < lo or target_gap < 4 or target_gap % 2:
        raise ValueError('Require lo>=3, hi>=lo, even target gap >=4')
    odds_lo = lo if lo%2 else lo+1
    odds_hi = hi if hi%2 else hi-1
    if odds_hi < odds_lo:
        raise ValueError('No odd coordinates in range')
    total = (odds_hi - odds_lo)//2+1
    sqrt_hi = math.isqrt(hi)
    cap = sqrt_hi if owner_cap is None else min(owner_cap, sqrt_hi)
    if cap < 2:
        raise ValueError('owner cap needs to be >= 2')
    if small_cutoff > cap:
        raise ValueError('small cutoff exceeds effective owner cap')
    ps = wave_primes_through(sqrt_hi+30)
    q_next = next((q for q in ps if q > small_cutoff), None)
    assert q_next is not None
    # The hot path uses modular strike rays on odd rail, not per-integer factorization.
    small_struck = bytearray(total)
    for q in ps:
        if q > small_cutoff or q*q > odds_hi:
            break
        if q == 2:
            continue
        for idx in odd_multiples_indices(q, odds_lo, odds_hi):
            small_struck[idx] = 1
    rough = [int(not v) for v in small_struck]
    tail_multiplicity = [0] * total
    tail_union_mask = bytearray(total)
    # True OMC layout: one packed u8 per physical block of 30 numbers.
    omc_wheel_base = odds_lo // 30
    omc_tail_union = bytearray(odds_hi // 30 - omc_wheel_base + 1)
    first_tail_owner = [0] * total
    for q in ps:
        if q <= small_cutoff or q > cap or q*q > odds_hi:
            continue
        for idx in odd_multiples_indices(q, odds_lo, odds_hi):
            if rough[idx]:
                tail_multiplicity[idx] += 1
                tail_union_mask[idx] = 1
                if small_cutoff >= 5:
                    n_phys = odds_lo + 2*idx
                    omc_tail_union[n_phys//30-omc_wheel_base] |= (1 << U30_TO_BIT[n_phys%30])
                if not first_tail_owner[idx]:
                    first_tail_owner[idx] = q
    lower_bound = [v-c for v,c in zip(rough,tail_multiplicity)]
    union_margin = [v-c for v,c in zip(rough,tail_union_mask)]
    p_rough, p_tail, p_lb = prefix(rough), prefix(tail_multiplicity), prefix(lower_bound)
    p_union = prefix(tail_union_mask)
    if small_cutoff >= 5:
        assert sum(byte.bit_count() for byte in omc_tail_union) == sum(tail_union_mask), 'OMC u8/popcount mismatch'
    # Window of exactly (g/2-1) consecutive odd composite positions is necessary
    # for a gap of width >=g between consecutive odd primes.
    interior_odd = target_gap//2-1
    window_rows = []
    certified_count = 0
    for start_i in range(max(0,total-interior_odd+1)):
        end_i = start_i+interior_odd
        survivors = p_rough[end_i]-p_rough[start_i]
        hits = p_tail[end_i]-p_tail[start_i]
        margin = survivors-hits
        or_closed = p_union[end_i]-p_union[start_i]
        certified = (cap >= sqrt_hi) and (margin >= 1)
        certified_count += certified
        if margin <= 1 or start_i%100 == 0:
            window_rows.append({'lo':odds_lo+2*start_i, 'hi':odds_lo+2*(end_i-1),
                                'rough_count':survivors,'future_raw_strikes':hits,
                                'raw_margin':margin,'union_margin_if_complete':survivors-or_closed,
                                'certified_prime_inside':certified})
    windows_total = max(0,total-interior_odd+1)
    cube_complete = q_next**3 > hi
    short_cell = interior_odd <= q_next  # width of interior odd coordinates < 2*q_next
    double_hit_positions = sum(bool(rough[i] and tail_multiplicity[i]>1) for i in range(total))
    if cube_complete and cap == sqrt_hi:
        assert double_hit_positions == 0, 'Cubic rough tail must be disjoint'
        assert all(0<=lower_bound[i]<=1 for i in range(total))
    independent = {}
    if verify:
        # Independent finite oracle: direct small-root trial-divisor checks.
        def actual_isprime(n):
            if n < 2: return False
            if n == 2: return True
            if n%2 == 0: return False
            k = 3
            while k*k <= n:
                if n%k == 0: return False
                k += 2
            return True
        exact_flags = [int(actual_isprime(odds_lo+2*i)) for i in range(total)]
        if cap >= sqrt_hi:
            assert all(x <= y for x,y in zip(lower_bound,exact_flags)), 'Invalid lower bound'
            assert union_margin == exact_flags, 'Full OMC union must equal prime indicator'
        if cap >= sqrt_hi and cube_complete:
            assert lower_bound == exact_flags, 'Cubic owner identity mismatch'
        if cap >= sqrt_hi:
            for s in range(windows_total):
                k=s+interior_odd
                if p_lb[k]-p_lb[s]>=1:
                    assert sum(exact_flags[s:k])>=1
        independent = {'odd_primes_in_range':sum(exact_flags),
                       'first_few_primes':[odds_lo+2*i for i,v in enumerate(exact_flags) if v][:12],
                       'margin_equals_primality_pointwise':cap>=sqrt_hi and cube_complete and lower_bound==exact_flags}
    # No statement about gaps with composite interior partly outside the tested interval.
    return {'window':[odds_lo,odds_hi], 'target_gap':target_gap,
            'required_odd_composite_run':interior_odd,
            'small_root_cutoff':small_cutoff,'next_prime_after_cutoff':q_next,
            'cube_frontier_qnext_cubed':q_next**3,'subcubic_complete':cube_complete,
            'odd_short_cell_injective':short_cell,
            'owner_cap':cap,'sqrt_hi':sqrt_hi,'all_owner_stages_complete':cap>=sqrt_hi,
            'odd_coordinate_count':total,'small_root_survivors':sum(rough),
            'raw_future_strikes':sum(tail_multiplicity),
            'future_strike_union_popcount':sum(tail_union_mask),
            'omc_u8_wheel_count':len(omc_tail_union) if small_cutoff>=5 else None,
            'omc_u8_tail_popcount':sum(byte.bit_count() for byte in omc_tail_union) if small_cutoff>=5 else None,
            'collision_credit_raw_minus_union':sum(tail_multiplicity)-sum(tail_union_mask),
            'omc_union_exact_prime_count_if_complete':sum(union_margin) if cap>=sqrt_hi else None,
            'double_tail_hits_on_rough':double_hit_positions,
            'globally_computed_lower_margin':sum(lower_bound),
            'tested_interior_windows':windows_total,
            'windows_certified_prime_by_rq_minus_tq':certified_count,
            'windows_not_certified':windows_total-certified_count,
            'excludes_gap_at_least_g_with_full_interior_in_range':bool(windows_total and certified_count==windows_total),
            'status':'FULL_FINITE_EXCLUSION_CERTIFICATE' if windows_total and certified_count==windows_total
                      else ('PARTIAL_FINITE_CERTIFICATE' if cap==sqrt_hi else 'INCOMPLETE_OWNER_HORIZON'),
            'sampled_and_uncertain_window_rows':window_rows[:40],
            'independent_oracle':independent}



def exact_width_first_incidence_replay(lo: int, last_start: int, g: int) -> dict:
    """Exact-width first occurrence logic, distinct from maximal-tail exclusion.

    The characterization is:
      not ExactGap_g(p) iff nonprime(p) OR nonprime(p+g) OR
                                 a prime exists strictly between p and p+g.
    All marks below are exact proper modular strikes through sqrt(last_start+g).
    """
    if lo < 3 or last_start < lo or g < 4 or g%2:
        raise ValueError('Require lo>=3, last_start>=lo, g even >=4')
    odd_lo=lo|1
    odd_hi=(last_start+g)|1
    count=(odd_hi-odd_lo)//2+1
    flags=bytearray(count)  # 0 still prime-survivor; 1 marked composite
    primes=wave_primes_through(math.isqrt(odd_hi)+30)
    for q in primes:
        if q*q>odd_hi:
            break
        if q==2:continue
        for idx in odd_multiples_indices(q,odd_lo,odd_hi):
            flags[idx]=1
    is_prime=[int(not bit) for bit in flags]
    pp=prefix(is_prime)
    candidate_starts=(last_start-odd_lo)//2+1
    counts={'left_endpoint_composite':0,'left_prime_right_composite':0,
            'both_endpoints_prime_but_interior_has_prime':0,'exact_width_gap':0}
    exact_starts=[]
    for i in range(candidate_starts):
        p=odd_lo+2*i
        off=g//2
        if not is_prime[i]:
            counts['left_endpoint_composite']+=1
        elif not is_prime[i+off]:
            counts['left_prime_right_composite']+=1
        elif pp[i+off]-pp[i+1] >0:
            counts['both_endpoints_prime_but_interior_has_prime']+=1
        else:
            counts['exact_width_gap']+=1
            exact_starts.append(p)
    assert sum(counts.values())==candidate_starts
    return {'start_domain':[odd_lo,last_start], 'gap_width':g,
            'first_exact_gap_start_in_domain':exact_starts[0] if exact_starts else None,
            'all_exact_starts_in_domain':exact_starts,
            'candidate_starts_checked':candidate_starts,'exclusion_reasons':counts,
            'finite_width_first_incidence_certified_at_last_start':exact_starts==[last_start],
            'owner_horizon_complete':True}


def analyze_model(dataset: Path, warmup: int=30) -> dict:
    with dataset.open(newline='') as f:
        rows = list(csv.DictReader(f))
    rows.sort(key=lambda r:int(r['gap_g']))
    features = {
      'HL':'err_hl', 'W210_typical':'err_w210_typ',
      'W2310_typical':'err_w2310_typ', 'W210_tail':'err_w210_max_tail'}
    stats = {}
    for name,key in features.items():
        err = [float(r[key]) for r in rows]
        stats[name] = {'count':len(err), 'mean_log_error':round(mean(err),5),
                       'mae_log':round(mean(abs(e) for e in err),5),
                       'min_log_error':min(err),'max_log_error':max(err),
                       'error_negative_count':sum(e<0 for e in err)}
    # Online-in-gap-width retrospective prediction: error envelope at each width
    # is determined only from the smaller-width rows (not a future-proof bound).
    rolling = {}
    holdout = {}
    for name in ['W210_typical','W2310_typical','W210_tail']:
        key=features[name]
        passed=0
        failures=[]
        for i in range(warmup, len(rows)):
            previous=[float(x[key]) for x in rows[:i]]
            err=float(rows[i][key])
            if min(previous)<=err<=max(previous): passed+=1
            else: failures.append({'gap':int(rows[i]['gap_g']),'error':err,
                                  'prior_min':min(previous),'prior_max':max(previous)})
        rolling[name]={'warmup_widths':warmup,'later_widths':len(rows)-warmup,
                       'within_previous_error_envelope':passed,
                       'outside_previous_error_envelope':failures}
        fixed_min=min(float(x[key]) for x in rows[:warmup])
        fixed_max=max(float(x[key]) for x in rows[:warmup])
        outside_fixed=[int(x['gap_g']) for x in rows[warmup:]
                       if not fixed_min<=float(x[key])<=fixed_max]
        holdout[name]={'first_widths_used':warmup, 'later_widths':len(rows)-warmup,
                       'training_error_min':fixed_min,'training_error_max':fixed_max,
                       'within_fixed_training_envelope':len(rows)-warmup-len(outside_fixed),
                       'exceptions':outside_fixed}
    violations=[]
    for row in rows:
        err=float(row['err_w210_max_tail'])
        if err<0:
            violations.append({'gap':int(row['gap_g']),
                               'first_start':int(row['first_incidence_p1']),
                               'actual_log_start':float(row['ln_p1']),
                               'tail_predicted_log_start':float(row['pred_5up_w210_max_tail']),
                               'log_early_by':round(-err,4)})
    return {'dataset':str(dataset),'tested_widths':len(rows),
            'notes':'Archived finite retrospective test: no model bound is a theorem',
            'model_stats':stats, 'w210_tail_not_a_valid_lower_bound':violations,
            'online_width_ordered_empirical_envelopes':rolling,
            'fixed_training_envelope_holdout':holdout}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--dataset',type=Path,default=Path('v08_gate1_w210_all_gaps.csv'))
    ap.add_argument('--lo',type=int,default=1_000_000)
    ap.add_argument('--hi',type=int,default=1_004_000)
    ap.add_argument('--gap',type=int,default=44)
    ap.add_argument('--cutoff',type=int,default=100)
    ap.add_argument('--owner-cap',type=int)
    ap.add_argument('--no-independent-oracle',action='store_true')
    ap.add_argument('--exact-width',type=int,default=10)
    ap.add_argument('--exact-last-start',type=int,default=139)
    ap.add_argument('--output-dir',type=Path,default=Path('first_incidence_owner_research_v1'))
    args=ap.parse_args()
    args.output_dir.mkdir(parents=True,exist_ok=True)
    model=analyze_model(args.dataset) if args.dataset.is_file() else None
    exact=analyze_window(args.lo,args.hi,args.gap,args.cutoff,args.owner_cap,
                         verify=not args.no_independent_oracle)
    exactwidth=exact_width_first_incidence_replay(3,args.exact_last_start,args.exact_width)
    report={'research_version':'v1','model_research':model,'owner_research':exact,
            'exact_width_first_incidence_research':exactwidth}
    (args.output_dir/'research_results.json').write_text(json.dumps(report,indent=2)+'\n')
    with (args.output_dir/'gap_window_owner_margins.csv').open('w',newline='') as f:
        fw=csv.DictWriter(f,fieldnames=['lo','hi','rough_count','future_raw_strikes','raw_margin','union_margin_if_complete','certified_prime_inside'])
        fw.writeheader();fw.writerows(exact['sampled_and_uncertain_window_rows'])
    print('5UP first-incidence research v1')
    if model:
        print(f"Model: {model['tested_widths']} widths; maximal-tail lower-floor violations: {len(model['w210_tail_not_a_valid_lower_bound'])}")
        for k,r in model['online_width_ordered_empirical_envelopes'].items():
            print(f"  {k}: {r['within_previous_error_envelope']}/{r['later_widths']} in prior-width envelope")
    print('Finite owner window:',exact['window'],'g=',args.gap,
          'q_next=',exact['next_prime_after_cutoff'],
          'subcubic=',exact['subcubic_complete'],
          'complete=',exact['all_owner_stages_complete'])
    print('  rough=',exact['small_root_survivors'],'future strikes=',exact['raw_future_strikes'],
          'margin=',exact['globally_computed_lower_margin'],
          'overlap-credit=',exact['collision_credit_raw_minus_union'],
          'multiple future hits=',exact['double_tail_hits_on_rough'])
    print('  certified windows=',exact['windows_certified_prime_by_rq_minus_tq'],
          '/',exact['tested_interior_windows'], 'status=',exact['status'])
    print('Exact-width gap', args.exact_width, 'first start:',exactwidth['first_exact_gap_start_in_domain'],
          'at last start?',exactwidth['finite_width_first_incidence_certified_at_last_start'])
    print('  Saved:',args.output_dir)

if __name__=='__main__':
    main()
