"""Post-seal physical receiver check, split by the unique factor above N."""
import json
from collections import Counter
from hashlib import sha256
from algebra import F, ZERO, TICK, combine, divide, evaluate, grid, plus, scale, sub
from arithmetic import SCALE, address, log_interval
from run import HERE, Problem


def direct_log(a, b):
    lo, hi = log_interval(a, b)
    return F(lo, SCALE), F(hi, SCALE)


def tally(model):
    n = model.n
    L = n*n
    x = Counter()
    smooth = primes = 0
    residual = {}
    direct = ZERO
    raw_rows = Counter()
    factors_of_L = {2: 2*(n.bit_length()-1)}
    for m in range(L+1, L+2*n+1):
        q = m
        valuations = {}
        for p in model.ps:
            while q % p == 0:
                valuations[p] = valuations.get(p, 0)+1
                q //= p
        d = m // q
        assert address(m, d, n) == (q, 0)
        for j in model.D:
            raw_rows[j] += int(d % j == 0)
        if q == 1:
            smooth += 1
            combine(residual, valuations)
            combine(residual, factors_of_L, -1)
            direct = plus(direct, direct_log(m, L))
        elif d == 1:
            assert q > n
            primes += 1
        else:
            assert 2 <= d <= n < q and m < (n+1)**2
            x[d] += 1
    assert smooth + sum(x.values()) + primes == 2*n
    assert [raw_rows[d] for d in model.D] == model.b
    # Equality of formal prime exponents proves charge = B + smooth residual.
    charge = {}
    combine(charge, factors_of_L, primes)
    for d, pop in x.items():
        combine(charge, model.cost[d], pop)
    difference = dict(charge)
    combine(difference, model.B, -1)
    combine(difference, residual, -1)
    assert not difference
    lo, hi = evaluate(residual)
    assert hi >= direct[0] and lo <= direct[1] and direct[0] > 0
    assert all(x[d] <= model.fixed[d] <= model.raw[d] for d in model.raw)
    return primes, smooth, x, residual, direct


def rate_check(model, counts):
    n = model.n
    by_d = {d: scale(direct_log(n*n, d), F(counts[d]*d, 2*n))
            for d in range(2, n+1)}
    winner = max(by_d, key=lambda d:by_d[d][0])
    rivals = [v[1] for d, v in by_d.items() if d != winner]
    assert by_d[winner][0] > max(rivals)
    return {'maximizing_d': winner, 'slice_count': counts[winner],
            'C_actual_ticks': grid(by_d[winner]), 'runner_up_upper_ticks':grid((max(rivals),)*2)[1],
            'total_actual_mixed_count': sum(counts.values()),
            'nonzero_physical_slice_counts': {d:counts[d] for d in sorted(counts)},
            'slice_count_sha256': sha256(json.dumps([counts[d] for d in range(2,n+1)],
                                                    separators=(',', ':')).encode()).hexdigest()}


def positive_lower(model, proof, h, real_primes, smooth_residual):
    # y is the same rigorously priced prefix dual as the prospective receipt.
    y = model.dual(proof, False)
    offset = {}
    for d, b in zip(model.D, model.b):
        combine(offset, y.get(d, {}), b)
    upper = evaluate(offset)
    for d in model.cost:
        price = dict(model.cost[d])
        combine(price, model.cost_at(y,d), -1)
        lo, hi = evaluate(price)
        cap = model.fixed[d] if d <= h else model.raw[d]
        upper = plus(upper, scale((max(F(0),lo), max(F(0),hi)), cap))
    lnL = direct_log(model.n**2, 1)
    denom = sub(lnL, evaluate(y.get(1,{})))
    assert denom[0] > 0
    gap = sub(evaluate(model.B), upper)
    base_lower = divide(gap, denom)
    true_lower = divide(plus(gap,smooth_residual), denom)
    assert base_lower[0] > 0 and real_primes >= true_lower[0]
    ceil_low = lambda a: -(-a[0].numerator // a[0].denominator)
    return {'forced_through_d':h,'certified_dual_price_ticks':grid(upper),
            'y1_ticks':grid(evaluate(y.get(1,{}))),
            'one_prime_net_charge_ticks':grid(denom),'B_only_lower_expression_ticks':grid(base_lower),
            'B_plus_R_lower_expression_ticks':grid(true_lower),
            'certified_integer_count_from_B':ceil_low(base_lower),
            'post_truth_integer_count_from_B_plus_R':ceil_low(true_lower)}


def produce():
    rows = []
    for n in (128,256,512):
        model = Problem(n,'physical')
        path = HERE/f'proposal_{n}_physical.txt'
        proposal = json.loads(path.read_bytes())
        pi, sm, x, residual, direct = tally(model)
        # log(1+u/L) < u/L. Summing every address also bounds the smooth subset.
        residual_ceiling = F(sum(range(1,2*n+1)), n*n)
        assert residual_ceiling == 2+F(1,n) and direct[1] < residual_ceiling
        previous = proposal['break']-1
        old = model.verify_basis(proposal['cert'][str(previous)],previous)
        old_surplus = old['max_mixed_log_minus_required_ticks']
        assert old['zero_prime_feasible'] and F(old_surplus[0],TICK) > residual_ceiling
        robust = {'previous_prefix':previous,'previous_zero_prime_surplus_ticks':old_surplus,
                  'unconditional_R_upper_exclusive':str(residual_ceiling),
                  'same_first_collapse_for_every_R_in_range':True}
        prefixes = [positive_lower(model,proposal['cert'][str(h)],h,pi,direct)
                    for h in (proposal['break'],n)]
        rows.append({'N':n,'evidence_class':'CERTIFIED_FINITE','true_prime_count':pi,
                     'mixed_count':sum(x.values()),'smooth_count':sm,
                     'smooth_R_ticks':grid(direct),'effective_B_plus_R_ticks':grid(plus(evaluate(model.B),direct)),
                     'full_native_caps_surplus_over_truth':sum(model.fixed[d]-x[d] for d in model.fixed),
                     'R_formal_prime_exponents':dict(sorted(residual.items())),
                     'exact_identity_residual':{},'C_actual':rate_check(model,x),
                     'dual_source_sha256':sha256(path.read_bytes()).hexdigest(),'prefix_certificates':prefixes,
                     'robust_physical_breakpoint':robust})
    return {'evidence_class':'CERTIFIED_FINITE','phase':'post_truth_physical_only',
            'dyadic_denominator':TICK,'rows':rows}


if __name__=='__main__':
    (HERE/'physical.json').write_text(json.dumps(produce(),sort_keys=True,separators=(',',':'))+'\n')
