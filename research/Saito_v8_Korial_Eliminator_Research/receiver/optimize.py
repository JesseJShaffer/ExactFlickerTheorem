"""Optimize the four-receiver lower certificate using exact rational arithmetic."""
import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
F = Fraction
PARITY = (-1, 1, -1, 1, -1, 1)
C6 = (2, 1, -1, -2, -1, 1)
ENDS = (F(0), F(1))
REPLAY_WEIGHTS = (F(0), F(1, 2), F(1))


def factors(t):
    return [(1 - t) * a + t * b for a, b in zip(PARITY, C6)]


def interval(coeff, ticks, scale):
    # Direct support function of the six signed phase-mass intervals.
    pairs = [sorted((a * low, a * high)) for a, (low, high) in zip(coeff, ticks)]
    return tuple(F(sum(endpoints), scale) for endpoints in zip(*pairs))


def summarize(n, ticks, scale, t):
    a = factors(t)
    low, high = interval(a, ticks, scale)
    allowance = 2 * (1 - t)
    lo, hi = allowance - high / n, allowance - low / n
    return dict(a_residues_0_to_5=list(map(str, a)),
                allowance_bits_per_N=str(allowance), S_lambda_bits=list(map(str, (low, high))),
                finite_slack_bits_per_N=list(map(str, (lo, hi))),
                certified_slack_lower_microbits_per_N=(lo * 10**6).__floor__())


def load_shells():
    receipt = json.loads((HERE / 'receipt.json').read_text())
    assert receipt['width'] == 2310 and receipt['beta'] == '9/8' and receipt['log_base'] == 2
    assert receipt['full_carrier'] and not receipt['prefix_cap_used']
    shells = {}
    scale = receipt['dyadic_scale']
    for shell in receipt['shells']:
        n = shell['N']
        assert n not in shells
        bands = shell['phase_rows']
        assert len(bands) == 2 and all(len(row) == 6 for row in bands)
        assert all(0 <= count <= lower <= upper for row in bands for count, lower, upper in row)
        total = [(sum(item[1] for item in pair), sum(item[2] for item in pair))
                 for pair in zip(*bands)]
        assert sum(item[0] for band in bands for item in band) + shell['j1_prime_terms_excluded'] + shell['integers_with_no_prime_above_cutoff'] == 2 * n
        for name, band in zip(('2_to_2310', 'above_2310', 'all'),
                              ([r[1:] for r in bands[0]], [r[1:] for r in bands[1]], total)):
            for field, weights in [('S2', PARITY), ('B6', tuple(-x for x in C6))]:
                assert list(map(str, interval(weights, band, scale))) == shell['enclosures_bits'][name][field]
        for lam in REPLAY_WEIGHTS:
            assert summarize(n, total, scale, lam/(1+lam)) == shell['lambda_certificates'][str(lam)]
        shells[n] = total
    assert sorted(shells) == [1000000, 1000001, 1000455, 1002160]
    return shells, scale


def optimize():
    shells, scale = load_shells()
    sign_changes = {F(a, a-b) for a, b in zip(PARITY, C6) if a*b < 0}
    breaks = sorted({*ENDS, *sign_changes})
    lines_by_interval, candidates = [], set(breaks)

    def shell_lower(n, t):
        _, upper = interval(factors(t), shells[n], scale)
        return 2*(1-t) - upper/n

    for left, right in zip(breaks, breaks[1:]):
        lines = {}
        for n in shells:
            slope = (shell_lower(n, right) - shell_lower(n, left)) / (right-left)
            intercept = shell_lower(n, left) - left*slope
            assert shell_lower(n, (left+right)/2) == intercept + slope*(left+right)/2
            lines[n] = (intercept, slope)
        crossings = []
        for n, m in combinations(lines, 2):
            a, b = lines[n]
            c, d = lines[m]
            if b == d:
                continue  # Parallel or coincident; endpoints suffice.
            crossing = (c-a)/(b-d)
            if left <= crossing <= right:
                candidates.add(crossing)
                crossings.append(dict(t=str(crossing), shells=[n,m]))
        lines_by_interval.append(dict(t_interval=list(map(str,(left,right))),
            shell_lines={str(n):list(map(str,line)) for n,line in lines.items()},
            crossings=crossings))

    def profile(t):
        lower = {n:shell_lower(n,t) for n in shells}
        value = min(lower.values())
        return dict(t=str(t), admissible=t<1, lambda_value=str(t/(1-t)) if t<1 else None,
                    minimum_lower_bits_per_N=str(value),
                    certified_lower_microbits_per_N=(value*10**6).__floor__(),
                    active_shells=[n for n,v in lower.items() if v==value],
                    per_shell_lower_bits_per_N={str(n):str(v) for n,v in lower.items()})

    profiles = [profile(t) for t in sorted(candidates)]
    winner = max(profiles, key=lambda p:F(p['minimum_lower_bits_per_N']))
    best = F(winner['minimum_lower_bits_per_N'])
    assert sum(F(p['minimum_lower_bits_per_N'])==best for p in profiles)==1 and winner['admissible']
    optimum_lambda = F(winner['lambda_value'])

    # Concavity of the lower envelope in t and monotonicity of lambda -> t allow
    # selection of just the two neighboring grid points per fixed denominator.
    def simple_choice(denom_cap):
        frontier = set()
        for q in range(1,denom_cap+1):
            j = int(optimum_lambda*q)
            frontier.update((F(j,q), F(j+1,q)))
        below = max(x for x in frontier if x<=optimum_lambda)
        above = min(x for x in frontier if x>=optimum_lambda)
        choices = [profile(lam/(1+lam)) for lam in (below,above)]
        selected = max(choices,key=lambda p:F(p['minimum_lower_bits_per_N']))
        return dict(cap=denom_cap, bracketing_lambdas=list(map(str,(below,above))), best=selected,
                    loss_from_certified_optimum_bits_per_N=str(best-F(selected['minimum_lower_bits_per_N'])))

    return dict(scope='Four specified beta=9/8 shells; exact maximum of the common certified lower bound from the released phase boxes, in log2 bits per N.',
                weight_convention='t=lambda/(1+lambda), a=(1-t)*parity+t*c6; c6=minus published B6 array, 2*A_bits=2*(1-t).',
                positive_drift_domain='0 <= t < 1; t=1 included only as one-sided limit.',
                rechecked_lambdas=list(map(str,REPLAY_WEIGHTS)),sign_switches=list(map(str,sorted(sign_changes))),
                line_convention='intercept, slope in t for normalized lower slack',
                affine_pieces=lines_by_interval,candidate_profiles=profiles,common_optimum=winner,
                simple_rational_choices=[simple_choice(12),simple_choice(100)])


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    write = parser.parse_args().write
    result = optimize()
    output = HERE/'optimum.json'
    if write:
        output.write_text(json.dumps(result,indent=2)+'\n')
    else:
        assert json.loads(output.read_text()) == result
    print('PASS four complete receivers at lambda=0,1/2,1 and common rational optimum.')
    for p in [result['common_optimum'],*(q['best'] for q in result['simple_rational_choices'])]:
        print('lambda', p['lambda_value'], 'certified minimum',p['minimum_lower_bits_per_N'],
              'at N',p['active_shells'])
