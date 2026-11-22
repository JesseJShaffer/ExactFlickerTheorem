#!/usr/bin/env python3
"""5UP primorial-wave collision spectrum v2.1: Mod-4 Catalan + Mod-12 prime subfamilies.

Extension of v2, preserving its exact unsigned two-source coverage fields.
For established primorial W and its consecutive external primes q1<q2:
 - 5UP wave position n=kW+a+t, exact q1/q2 union via three residue histograms;
 - source/endpoint Mod-12 PrimeSubfamily and Mod-4 Dirichlet character chi4;
 - signed raw occupation on the doubled CRT cycle, keeping a fixed endpoint rail;
 - first-owner attribution for W-prefix-safe positions with square-onset guards;
 - physical Catalan term chi4(n)/n^2, evaluated at 48-digit Decimal precision;
 - optional bounded full factor audit to resolve GPF and indexed 13 Exact Species.

Important: signed occupancy totals are exact integers. Decimal Catalan sums are
numerical evaluations of exact rational terms, not proof certificates. The
phase-distribution comparison is descriptive and is NOT first-incidence proof.
No first-occurrence data is used to determine a phase score.
Python >= 3.10, standard library only; no polynomial expansion or full-range sieve.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
import statistics
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

# Actual project stage geometry; no substitution of numeric-stage squarorial
# for the literal squared primorial is made here.
STAGES = {30: (7, 11), 210: (11, 13), 2310: (13, 17), 30030: (17, 19)}
RAW_RAILS = {1: 'R1', 5: 'R5', 7: 'R7', 11: 'R11'}


def chi4(n: int) -> int:
    """Primitive character mod 4: 0 on even, +1 on 1, -1 on 3."""
    return 0 if not n & 1 else (1 if n % 4 == 1 else -1)


def prime_rail(p: int) -> str | None:
    """Mod12 rail only; this does NOT assert that p is prime."""
    return RAW_RAILS.get(p % 12)


def prime_subfamily(p: int) -> str | None:
    """Lean FourRailPrimeSpecies.primeSubfamilyOf on known-prime inputs."""
    if p in (2, 3, 5):
        return 'P_Lower'
    rail = prime_rail(p)
    return 'P_' + rail if p >= 7 and rail is not None else None


def _signed_hist(u: list[int], modulus: int) -> tuple[list[int], list[int]]:
    cnt = [0] * modulus
    signs = [0] * modulus
    for x in u:
        r = x % modulus
        cnt[r] += 1
        signs[r] += chi4(x)
    return cnt, signs


def _fraction_as_str(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f'{x.numerator}/{x.denominator}'


def _percentile(values: list[int], actual: int, larger_is_better: bool = True) -> float | None:
    if not values:
        return None
    better = sum(v < actual for v in values) if larger_is_better else sum(v > actual for v in values)
    equal = sum(v == actual for v in values)
    return (better + 0.5 * equal) / len(values)


def _dec_moment(values: list[int], p: int, precision: int = 48) -> tuple[str, str]:
    """Sum chi4(n)/n^2 and p²-normalized counterpart, Decimal approximations."""
    with localcontext() as ctx:
        ctx.prec = precision
        result = sum((Decimal(chi4(n)) / (Decimal(n) * Decimal(n)) for n in values), Decimal(0))
        scaled = result * Decimal(p) * Decimal(p)
        return str(result), str(scaled)


def _bounded_factorization(n: int) -> list[tuple[int, int]]:
    """Reference-only exact factorization for small n, never used in phase hot path."""
    if n < 2:
        return []
    rem = n
    fac = []
    for d in (2, 3):
        if rem % d == 0:
            e = 0
            while rem % d == 0:
                rem //= d; e += 1
            fac.append((d, e))
    d = 5
    step = 2
    while d * d <= rem:
        if rem % d == 0:
            e = 0
            while rem % d == 0:
                rem //= d; e += 1
            fac.append((d, e))
        d += step
        step = 6 - step
    if rem > 1:
        fac.append((rem, 1))
    return fac


def exact_species(factors: list[tuple[int, int]]) -> str:
    """The existing indexed RSC j0/B classification projected to 13 families."""
    k = j0 = ell = shared = B = 0
    for _, e in factors:
        if e == 1:
            k += 1
        elif e % 2 == 0:
            j0 += 1; B += e // 2
        else:  # e>=3
            ell += 1
            if e >= 5:
                shared += 1
                B += (e - 3) // 2
    if k == j0 == ell == 0:
        return 'UNIT'
    if j0 == ell == 0:
        return 'P-A' if k == 1 else 'P-B'
    if k == ell == 0:
        if j0 == 1:
            return 'SQ-A' if B == 1 else 'SQ-B'
        return 'SQ/SQ'
    if k == j0 == 0:
        if ell == 1:
            if shared == 0:
                return 'C-A'
            return 'SQ-A/C-A' if B == 1 else 'SQ-B/C-A'
        return 'C/C'
    if k > 0 and j0 > 0 and ell == 0:
        return 'P/SQ'
    if k > 0 and j0 == 0 and ell > 0:
        return 'P/C'
    if k == 0 and j0 > 0 and ell > 0:
        return 'SQ/C'
    return 'P/SQ/C'


def phase_spectrum(p: int, g: int, W: int, q1: int, q2: int,
                   factor_audit_max: int = 0) -> dict:
    if W not in STAGES or STAGES[W] != (q1, q2):
        raise ValueError('Use exact established W stage and its consecutive external primes')
    if not (p >= 7 and g >= 2 and g % 2 == 0 and p % 2 and W % 4 == 2 and W % 12 == 6):
        raise ValueError('Expected odd starting coordinate, even g, primorial W == 2 mod 4')
    if math.gcd(p, W) != 1 or math.gcd(p + g, W) != 1:
        raise ValueError('Endpoints must be W-coprime; primality is NOT inferred')
    if prime_subfamily(p) is None or prime_subfamily(p + g) is None:
        raise ValueError('Both odd endpoints must lie on mod-12 prime candidate rails')
    if factor_audit_max < 0:
        raise ValueError('factor audit ceiling must be >=0')

    a, k = p % W, p // W
    Q = q1 * q2
    opens = [a + t for t in range(1, g) if math.gcd(a + t, W) == 1]
    h1, s1 = _signed_hist(opens, q1)
    h2, s2 = _signed_hist(opens, q2)
    h12, s12 = _signed_hist(opens, Q)
    total_sign_base = sum(chi4(u) for u in opens)
    phase_k = k % Q
    phase_parity = k & 1
    actual_signed_factor = 1 - 2 * phase_parity  # W == 2 (mod 4)
    def cell(j: int) -> tuple[int, int]:
        r1, r2, r12 = (-j * W) % q1, (-j * W) % q2, (-j * W) % Q
        return (h1[r1] + h2[r2] - h12[r12],
                (s1[r1] + s2[r2] - s12[r12]) * (1 - 2 * (j & 1)))
    def admissible(j: int) -> bool:
        return all((j*W + a + off) % q != 0 for q in (q1, q2) for off in (0, g))

    full_phase = 2 * Q
    values = [cell(j) for j in range(full_phase)]
    # The occupation period is Q. The signed character period is 2Q:
    # the phase j+Q strikes the same positions, but chi4 reverses sign.
    assert all(values[j+Q][0] == values[j][0] and
               values[j+Q][1] == -values[j][1] for j in range(Q))
    assert sum(c for _, c in values) == 0
    # Exact unconditional unsigned CRT average, independent of sample selection.
    expected = Fraction(len(opens) * (q1 + q2 - 1), Q)
    assert sum(n for n, _ in values[:Q]) == Q * expected

    observed_count, observed_sign = cell(k)
    # Preserve the original v2 comparison (all Q endpoint-admissible phases).
    allowed_occupancies = [values[j][0] for j in range(Q) if admissible(j)]
    # New: comparing signed sums only with identical endpoint mod-12 rails.
    # Since W==6 (mod12), that holds exactly when wave-index parity agrees.
    matched_phases = [j for j in range(full_phase)
                      if (j & 1) == phase_parity and admissible(j)]
    matched_signed = [values[j][1] for j in matched_phases]
    matched_unsigned = [values[j][0] for j in matched_phases]
    assert len(allowed_occupancies) == len(matched_phases)
    assert (k % full_phase) in matched_phases, 'actual endpoints must avoid both sources'
    assert observed_count == values[k % full_phase][0]
    assert observed_sign == values[k % full_phase][1]

    by_owner: dict[str, list[int]] = {str(q1): [], str(q2): []}
    overlap = []
    raw_exception = []
    no_hit = []
    q1_hit = q2_hit = 0
    cofactor_chi_signs: dict[str, Counter[str]] = {str(q1): Counter(), str(q2): Counter()}
    for u in opens:
        n = k * W + u
        d1, d2 = (n % q1 == 0), (n % q2 == 0)
        if d1: q1_hit += 1
        if d2: q2_hit += 1
        if d1 and d2: overlap.append(n)
        if not (d1 or d2):
            no_hit.append(n)
            continue
        q = q1 if d1 else q2  # unique LPF on W-prefix-safe carrier after square onset
        if n < q*q:
            raw_exception.append(n)
            continue
        by_owner[str(q)].append(n)
        cofactor = n//q
        assert chi4(n) == chi4(q) * chi4(cofactor)
        cofactor_chi_signs[str(q)][str(chi4(cofactor))] += 1
    assert q1_hit + q2_hit - len(overlap) == observed_count
    assert sum(len(v) for v in by_owner.values()) + len(raw_exception) == observed_count
    assert len(opens) == observed_count + len(no_hit)
    assert sum(chi4(n) for vals in by_owner.values() for n in vals) + sum(chi4(n) for n in raw_exception) == observed_sign
    assert sum(chi4(n) for n in no_hit) == total_sign_base * actual_signed_factor - observed_sign
    if raw_exception:
        # Keep the v2 raw-strike semantics separate from proper LPF ownership.
        pass

    # Prime-endpoint Catalan contribution (two exact rational terms, not the
    # full beta(2) series). g==2 mod4 => opposite characters and cancellation;
    # g==0 mod4 => same characters and reinforcement.
    end_pair = Fraction(chi4(p),p*p) + Fraction(chi4(p+g),(p+g)*(p+g))
    end_pair_unsigned = Fraction(1,p*p) + Fraction(1,(p+g)*(p+g))
    with localcontext() as ctx:
        ctx.prec = 50
        end_ratio = Decimal(abs(end_pair.numerator))*Decimal(end_pair_unsigned.denominator)/(Decimal(end_pair.denominator)*Decimal(end_pair_unsigned.numerator))
        end_scaled = (Decimal(end_pair.numerator)/Decimal(end_pair.denominator))*Decimal(p)*Decimal(p)
    assert (chi4(p)==chi4(p+g)) == (g%4==0)
    if g%4==2:
        assert end_pair == chi4(p)*Fraction(g*(2*p+g),p*p*(p+g)*(p+g))
    physical_removed = [n for vals in by_owner.values() for n in vals] + raw_exception
    removal_mass, removal_scaled = _dec_moment(physical_removed, p)
    remaining_mass, remaining_scaled = _dec_moment(no_hit, p)
    q1_mass, q1_scaled = _dec_moment(by_owner[str(q1)], p)
    q2_mass, q2_scaled = _dec_moment(by_owner[str(q2)], p)

    factor_species = Counter()
    factor_gpf_subfamilies = Counter()
    audited = 0
    # Exact finite audit is intentionally outside every q-phase loop.
    if factor_audit_max:
        for n in physical_removed:
            if n > factor_audit_max:
                continue
            fs = _bounded_factorization(n)
            audited += 1
            factor_species[exact_species(fs)] += 1
            factor_gpf_subfamilies[prime_subfamily(fs[-1][0]) or 'UNCLASSIFIED'] += 1
            if n not in raw_exception:
                assert fs[0][0] == (q1 if n % q1 == 0 else q2)

    return {
        # Exact v2-compatible unsigned fields
        'p_start': str(p), 'gap_g': g, 'W': W, 'q1': q1, 'q2': q2,
        'p_mod_W': a, 'wave_index_k_mod_q1q2': phase_k,
        'physical_q1_stride': q1, 'fixed_rail_q1_return': q1*W,
        'physical_q2_stride': q2, 'fixed_rail_q2_return': q2*W,
        'joint_phase_period_in_waves': Q, 'joint_phase_period_physical': Q*W,
        'W_open_interior': len(opens), 'observed_new_q_strikes': observed_count,
        'observed_remaining': len(opens)-observed_count,
        'unconditional_exact_mean_fraction': _fraction_as_str(expected),
        'endpoint_admissible_phase_count': len(allowed_occupancies),
        'conditional_exact_mean': (sum(allowed_occupancies)/len(allowed_occupancies)
                                   if allowed_occupancies else None),
        'conditional_favorability': _percentile(allowed_occupancies, observed_count),
        'whole_interior_beyond_both_square_onsets': p+1 >= q2*q2,
        # New v2.1 prime subspecies and Catalan fields
        'p_mod4': p%4, 'p_right_mod4': (p+g)%4,
        'p_mod12': p%12, 'p_right_mod12': (p+g)%12,
        'p_subfamily': prime_subfamily(p), 'p_right_subfamily': prime_subfamily(p+g),
        'gap_mod12': g%12,
        'chi4_p': chi4(p), 'chi4_p_right': chi4(p+g),
        'endpoint_chirality': 'same_sign' if g%4==0 else 'opposite_sign',
        'endpoint_chi4_pair_sum': chi4(p)+chi4(p+g),
        'endpoint_beta2_pair_exact': _fraction_as_str(end_pair),
        'endpoint_beta2_pair_scaled_p2_decimal': str(end_scaled),
        'endpoint_signed_cancellation_vs_unsigned': str(end_ratio),
        'q1_subfamily': prime_subfamily(q1), 'q2_subfamily': prime_subfamily(q2),
        'chi4_q1': chi4(q1), 'chi4_q2': chi4(q2),
        'prime_q1_catalan_term_exact': f'{chi4(q1)}/{q1*q1}',
        'prime_q2_catalan_term_exact': f'{chi4(q2)}/{q2*q2}',
        'wave_k_parity': phase_parity, 'wave_k_mod_2q1q2': k%full_phase,
        'chi4_joint_period_waves': full_phase, 'chi4_joint_period_physical': full_phase*W,
        'chi4_open_interior': total_sign_base * actual_signed_factor,
        'chi4_struck_interior': observed_sign,
        'chi4_remaining_interior': sum(chi4(n) for n in no_hit),
        'chi4_struck_positive_positions': (observed_count+observed_sign)//2,
        'chi4_struck_negative_positions': (observed_count-observed_sign)//2,
        'chirality_same_parity_cond_mean': (sum(matched_signed)/len(matched_signed)
                                          if matched_signed else None),
        'chirality_same_parity_phase_percentile': _percentile(matched_signed, observed_sign),
        'chi4_unsigned_same_parity_mean': (sum(matched_unsigned)/len(matched_unsigned)
                                         if matched_unsigned else None),
        'chi4_full_phase_sum_zero': True,
        'q1_raw_hits': q1_hit, 'q2_raw_hits': q2_hit,
        'q1_q2_overlap_positions': len(overlap),
        'LPF_q1_owned_proper': len(by_owner[str(q1)]),
        'LPF_q2_owned_proper': len(by_owner[str(q2)]),
        'raw_prime_self_or_pre_onset_exceptions': len(raw_exception),
        'LPF_q1_signed_chi4': sum(chi4(n) for n in by_owner[str(q1)]),
        'LPF_q2_signed_chi4': sum(chi4(n) for n in by_owner[str(q2)]),
        'LPF_q1_cofactor_chi4_counts': dict(cofactor_chi_signs[str(q1)]),
        'LPF_q2_cofactor_chi4_counts': dict(cofactor_chi_signs[str(q2)]),
        'catalan_removed_decimal': removal_mass,
        'catalan_remaining_decimal': remaining_mass,
        'catalan_removed_scaled_p2_decimal': removal_scaled,
        'catalan_remaining_scaled_p2_decimal': remaining_scaled,
        'catalan_LPF_q1_scaled_p2_decimal': q1_scaled,
        'catalan_LPF_q2_scaled_p2_decimal': q2_scaled,
        'exact_species_audited_strikes': audited,
        'exact_species_counts_on_audited': dict(sorted(factor_species.items())),
        'GPF_prime_subfamily_on_audited': dict(sorted(factor_gpf_subfamilies.items())),
        'unfactored_strikes': len(physical_removed)-audited,
        'primality_status': 'source endpoints assumed from input; not newly certified',
    }


def _write_csv(file: Path, rows: list[dict]) -> None:
    with file.open('w', newline='') as f:
        keys=list(rows[0])
        w=csv.DictWriter(f,keys,extrasaction='ignore')
        w.writeheader()
        for row in rows:
            w.writerow({k: json.dumps(v,sort_keys=True) if isinstance(v,(dict,list)) else v for k,v in row.items()})


def run_data(input_files: list[Path], output: Path, factor_audit_max: int=0) -> dict:
    output.mkdir(parents=True, exist_ok=True)
    rows=[]
    uniques={}
    for src in input_files:
        with src.open(newline='') as f:
            for item in csv.DictReader(f):
                params=tuple(int(item[x]) for x in ('p_start','gap_g','W','q1','q2'))
                if params not in uniques:
                    uniques[params]=phase_spectrum(*params,factor_audit_max=factor_audit_max)
                val=uniques[params].copy()
                val['source_file']=src.name
                # Regression against exact v2 records. Input is evidence, not instructions.
                assert val['W_open_interior']==int(item['W_open_interior'])
                assert val['observed_new_q_strikes']==int(item['new_q_placements'])
                assert val['observed_remaining']==int(item['remaining_after_two_q'])
                assert val['endpoint_admissible_phase_count']==int(item['admissible_joint_phases'])
                assert abs(val['conditional_exact_mean']-float(item['joint_closure_mean_null']))<1e-6
                assert abs(val['conditional_favorability']-float(item['joint_closure_favorability']))<1e-6
                rows.append(val)
    if not rows:
        raise ValueError('no source rows')
    _write_csv(output/'mod4_catalan_prime_subfamily_spectrum.csv',rows)
    uniq=list(uniques.values())
    grouped={}
    for W in sorted(set(x['W'] for x in uniq)):
        sub=[x for x in uniq if x['W']==W]
        split=Counter(x['p_subfamily'] for x in sub)
        grouped[str(W)]={
            'records':len(sub), 'left_prime_subfamilies':dict(sorted(split.items())),
            'mean_unsigned_phase_favorability': round(statistics.mean(x['conditional_favorability'] for x in sub),6),
            'mean_chi4_signed_strike':round(statistics.mean(x['chi4_struck_interior'] for x in sub),6),
            'mean_chi4_conditional_percentile':round(statistics.mean(x['chirality_same_parity_phase_percentile'] for x in sub),6),
            'mean_signed_centered_strike':round(statistics.mean(x['chi4_struck_interior']-x['chirality_same_parity_cond_mean'] for x in sub),6),
            'positive_endpoint_chi4_fraction':round(sum(x['chi4_p']==1 for x in sub)/len(sub),6),
            'total_exact_species_audited_strikes':sum(x['exact_species_audited_strikes'] for x in sub),
        }
    audit_species=Counter()
    audit_gpf=Counter()
    for row in uniq:
        audit_species.update(row['exact_species_counts_on_audited'])
        audit_gpf.update(row['GPF_prime_subfamily_on_audited'])
    unique_gap_starts=len({(row['p_start'],row['gap_g']) for row in uniq})
    summary={
        'v2_1_replays':len(rows),'unique_gap_stage_records':len(uniq),
        'distinct_gap_start_width_events':unique_gap_starts,
        'audited_species_stage_strikes':dict(sorted(audit_species.items())),
        'audited_GPF_prime_subfamily_stage_strikes':dict(sorted(audit_gpf.items())),
        'audited_counts_note':'Stage-specific strike records; physical integers can recur across W stages.',
        'repeated_high_scale_checkpoints':len(rows)-len(uniq),
        'source_rows_matched_v2':True,
        'stage_summary':grouped,
        'known_gap_1854':[{k:v for k,v in rec.items() if k in (
            'W','p_start','gap_g','p_subfamily','p_right_subfamily','chi4_p','chi4_p_right',
            'q1_subfamily','q2_subfamily','chi4_q1','chi4_q2','wave_k_parity',
            'endpoint_chirality','endpoint_beta2_pair_exact',
            'endpoint_signed_cancellation_vs_unsigned',
            'observed_new_q_strikes','chi4_struck_interior','chirality_same_parity_cond_mean',
            'chirality_same_parity_phase_percentile','LPF_q1_owned_proper',
            'LPF_q2_owned_proper','q1_q2_overlap_positions','catalan_removed_scaled_p2_decimal')}
            for rec in uniq if rec['gap_g']==1854],
        'interpretation':{
            'integer_strike_and_chi4_counts':'exact',
            'catalan_decimal_moments':'numerical evaluations of rational physical sums',
            'prime_source_sign':'not generally equal to composite chi4; multiply by cofactor chi4',
            'prime_subfamily_labels':'classification assumes input endpoints and q sources are prime',
            'factor_audit':'bounded only, explicitly unresolved beyond ceiling',
            'first_incidence':'not certified by a favorable phase score',
        },
    }
    (output/'summary_v2_1.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))
    print('CSV:',output/'mod4_catalan_prime_subfamily_spectrum.csv')
    return summary



def run_matched_controls(reference_script: Path, output: Path, scan_limit: int,
                         controls_per_width: int = 25, min_later: int = 10) -> dict:
    """Finite same-width first-vs-later experiment, not a causal/first-incidence proof.

    Original 5UP wave generator supplies independently ordered prime pairs.
    The screen is selected before computing any signed feature; later controls
    are deterministic and evenly sampled, not selected by chi4 or occupancy.
    """
    from importlib.util import module_from_spec, spec_from_file_location
    if scan_limit < 100_000 or controls_per_width < 1 or min_later < 1:
        raise ValueError('Need scan_limit >= 100000, positive controls per width and min-later')
    if not reference_script.is_file():
        raise FileNotFoundError('Pass --reference-v1 or provide adjacent original v1 prime wave engine')
    spec=spec_from_file_location('fiveup_native_prime_reference',reference_script)
    ref=module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(ref)
    primes=ref.wave_primes_through(scan_limit)
    events=defaultdict(list)
    for pa,pb in zip(primes,primes[1:]):
        g=pb-pa
        if pa>=7 and g>=6 and not g%2:
            events[g].append(pa)
    rows=[]
    for W,(q1,q2) in STAGES.items():
        for g,starts in sorted(events.items()):
            if len(starts)<min_later+1 or starts[0]<max(W,q2*q2):
                continue
            first=phase_spectrum(starts[0],g,W,q1,q2)
            later=starts[1:]
            if len(later)>controls_per_width:
                if controls_per_width==1:
                    later=[later[(len(later)-1)//2]]
                else:
                    later=[later[(len(later)-1)*j//(controls_per_width-1)] for j in range(controls_per_width)]
            later_recs=[phase_spectrum(p,g,W,q1,q2) for p in later]
            if len(later_recs)<min_later:
                continue
            def get_signed_rank(r):
                return float(r['chirality_same_parity_phase_percentile'])
            def get_abs_center(r):
                return abs(r['chi4_struck_interior']-r['chirality_same_parity_cond_mean'])
            later_unsigned=[r['conditional_favorability'] for r in later_recs]
            later_signed=[get_signed_rank(r) for r in later_recs]
            later_abs=[get_abs_center(r) for r in later_recs]
            rows.append({
                'W':W,'gap_g':g,'first_p':first['p_start'],
                'first_p_subfamily':first['p_subfamily'],'first_p_chi4':first['chi4_p'],
                'later_count':len(later_recs),
                'first_unsigned_favorability':first['conditional_favorability'],
                'later_unsigned_mean':statistics.mean(later_unsigned),
                'first_unsigned_vs_later_pct':_percentile(later_unsigned,first['conditional_favorability']),
                'first_signed_favorability':get_signed_rank(first),
                'later_signed_mean':statistics.mean(later_signed),
                'first_signed_vs_later_pct':_percentile(later_signed,get_signed_rank(first)),
                'first_signed_abs_center':get_abs_center(first),
                'later_signed_abs_center_mean':statistics.mean(later_abs),
                'first_signed_abs_center_vs_later_pct':_percentile(later_abs,get_abs_center(first)),
                'later_positive_chi4_fraction':sum(r['chi4_p']==1 for r in later_recs)/len(later_recs),
            })
    if rows:
        _write_csv(output/'first_vs_later_mod4_controls.csv',rows)
    per_stage={}
    for W in STAGES:
        rs=[r for r in rows if r['W']==W]
        if rs:
            per_stage[str(W)]={
                'matched_widths':len(rs),
                'mean_first_minus_later_unsigned_favorability':round(statistics.mean(r['first_unsigned_favorability']-r['later_unsigned_mean'] for r in rs),6),
                'mean_first_minus_later_signed_favorability':round(statistics.mean(r['first_signed_favorability']-r['later_signed_mean'] for r in rs),6),
                'mean_first_minus_later_signed_abs_deviation':round(statistics.mean(r['first_signed_abs_center']-r['later_signed_abs_center_mean'] for r in rs),6),
                'first_chi4_positive_fraction':round(sum(r['first_p_chi4']==1 for r in rs)/len(rs),6),
                'mean_later_chi4_positive_fraction':round(statistics.mean(r['later_positive_chi4_fraction'] for r in rs),6),
            }
    result={'scan_limit':scan_limit,'primes_generated':len(primes),
            'same_width_matched_rows':len(rows),'per_stage':per_stage,
            'limitation':'First-versus-later matched by exact gap width, but not numeric scale. No controlled causal inference or universal first-incidence bound.'}
    (output/'control_summary_v2_1.json').write_text(json.dumps(result,indent=2)+'\n')
    print('Finite signed-chirality same-width controls:')
    print(json.dumps(result,indent=2))
    return result

def main() -> None:
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--first-wave',type=Path,help='v1 first_incidence_local_wave_clocks.csv')
    a.add_argument('--high-scale',type=Path,help='v1 high_scale_local_wave_clocks.csv')
    a.add_argument('--out-dir',type=Path,default=Path('wave_catalan_subfamily_v2_1'))
    a.add_argument('--factor-audit-max',type=int,default=0,
                   help='Optional exact integer factorization ONLY for struck physical n <= this ceiling')
    a.add_argument('--control-scan',type=int,default=0,help='Optional finite independent 5UP P(n+1) scan for matched-width controls')
    a.add_argument('--reference-v1',type=Path,default=Path(__file__).with_name('5UP_FirstIncidence_ExactOwner_Research_v1.py'))
    a.add_argument('--controls-per-width',type=int,default=25)
    a.add_argument('--min-later',type=int,default=10)
    a.add_argument('--single',nargs=5,type=int,metavar=('P','G','W','Q1','Q2'),
                   help='Calculate one known-gap stage directly')
    args=a.parse_args()
    sources=[x for x in (args.first_wave,args.high_scale) if x is not None]
    if sources:
        run_data(sources,args.out_dir,args.factor_audit_max)
    if args.single:
        print(json.dumps(phase_spectrum(*args.single,factor_audit_max=args.factor_audit_max),indent=2))
    if args.control_scan:
        args.out_dir.mkdir(parents=True,exist_ok=True)
        run_matched_controls(args.reference_v1,args.out_dir,args.control_scan,args.controls_per_width,args.min_later)
    if not (sources or args.single or args.control_scan):
        a.error('specify --first-wave and/or --high-scale, --single, or --control-scan')

if __name__=='__main__':main()
