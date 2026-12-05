"""Fraction-free divisor Gram certificates on anchored factorial periods."""
import json
from fractions import Fraction
from math import prod

from check_crest_energy import drift, fraction_pair, raster, ticks, LOG_SCALE
from check_margin import constants
from crest_comparison import factorial_bank, outward, prefix_envelope


def exact_quotient(numerator, denominator):
    quotient, rem = divmod(numerator, denominator)
    assert rem == 0
    return quotient


def bareiss(matrix, rhs):
    """Return a common positive determinant and Cramer numerators."""
    rows = [list(row) + [value] for row, value in zip(matrix, rhs)]
    size = len(rows)
    previous = 1
    largest_bits = 0
    for k in range(size-1):
        pivot = rows[k][k]
        assert pivot > 0
        for i in range(k+1,size):
            incoming = rows[i][k]
            for j in range(k+1,size+1):
                entry = exact_quotient(pivot*rows[i][j]-incoming*rows[k][j],previous)
                rows[i][j] = entry
                largest_bits = max(largest_bits,entry.bit_length())
            rows[i][k] = 0
        previous = pivot
    determinant = rows[-1][-2]
    assert determinant > 0
    numerator = [0]*size
    for i in reversed(range(size)):
        residual = determinant*rows[i][-1]-sum(rows[i][j]*numerator[j] for j in range(i+1,size))
        numerator[i] = exact_quotient(residual,rows[i][i])
    assert all(sum(a*x for a,x in zip(row,numerator)) == determinant*b
               for row,b in zip(matrix,rhs))
    return determinant,numerator,largest_bits


def solve_crest(primes, first):
    support = {1: frozenset()}
    for p in primes:
        support.update({d*p:s|{p} for d,s in support.items()})
    W = prod(primes)
    fixed = sorted(d for d in support if d<first)
    assert len(support)<=128 and W not in fixed
    # In the coordinates z_f = sum_{f | d} b_d/d, the Gram form is diagonal.
    # Only the constraints b_d=mu(d) need a Schur system.
    jordan = {d:prod(p*p-1 for p in s) for d,s in support.items() if d>1}
    def sign(d, f):
        if support[d] <= support[f]:
            return -1 if (len(support[f])-len(support[d]))%2 else 1
        return 0
    rows = {d:{f:sign(d,f) for f in jordan} for d in fixed}
    J = jordan[W]
    inverse_jordan = {f:J//v for f,v in jordan.items()}
    gram = [[sum(rows[d][f]*rows[e][f]*inverse_jordan[f] for f in jordan)
             for e in fixed] for d in fixed]
    rhs = [(-1 if len(support[d])%2 else 1)*(W//d) for d in fixed]
    determinant,multipliers,bits = bareiss(gram,rhs)
    den = W*determinant
    z = {f:inverse_jordan[f]*sum(rows[d][f]*mu for d,mu in zip(fixed,multipliers)) for f in jordan}
    entries = {d:d*sum(sign(d,f)*val for f,val in z.items()) for d in support}
    assert sum(b//d for d,b in entries.items())==0
    assert all(entries[d]==(1 if len(support[d])%2==0 else -1)*den for d in fixed)
    assert all(sum(entries[d]//d for d in support if support[f]<=support[d]) == z[f]
               for f in jordan)
    return (den, entries),z,jordan,dict(dimension=len(fixed),divisors=len(support),
        elimination_peak_bits=bits,determinant_bits=determinant.bit_length())


def crest_profile(W,den,entries,cutoff):
    jumps = raster(entries,W)
    prior = min_h = max_h = total = squares = 0
    prefix = [Fraction(0)]
    for r in range(1,W+1):
        prior += jumps[r]
        min_h, max_h = min(min_h,prior),max(max_h,prior)
        total += prior
        squares += prior*prior
        if r<=cutoff:
            prefix.append(Fraction(prior,den))
    assert prior==0 and jumps[1]==den
    profile = prefix+[Fraction(min_h,den),Fraction(max_h,den)]
    return profile,total,squares,next(j for j in range(2,W+1) if jumps[j])


def certify(primes, first, reference, penalty, cutoff):
    (den,entries),z,jordan,solver = solve_crest(primes,first)
    W = prod(primes)
    summary,total,squares,first_strike = crest_profile(W,den,entries,cutoff)
    energy = sum(jordan[f]*v*v for f,v in z.items())
    assert first<=first_strike and 12*(W*squares-total*total)==W*W*energy
    calibration = [v/LOG_SCALE for v in drift(den,entries)]
    a = (outward(calibration[0]/reference[1]),outward(calibration[1]/reference[0],True))
    result = dict(period=W,first_correction=first_strike,
                  solver=solver,variance=fraction_pair(Fraction(energy,12*den*den)),
                  crest_span=fraction_pair(summary[-1]-summary[-2]),
                  calibration_ticks=ticks(calibration,1),
                  coefficient_denominator=den,coefficient_numerators=entries)
    result.update(envelope_certificate([(summary,a)],reference,penalty,cutoff))
    return result,(summary,a)


def envelope_certificate(banks,reference,penalty,cutoff):
    ell,upper = Fraction(1),Fraction(6,5)
    chosen = [0,0]
    for _ in range(16):
        options = [prefix_envelope(heights,a,ell,upper,cutoff) for heights,a in banks]
        low_winner = max(range(len(banks)),key=lambda i:options[i][0])
        high_winner = min(range(len(banks)),key=lambda i:options[i][1])
        lo,hi = options[low_winner][0],options[high_winner][1]
        if ell<lo:
            ell = lo
            chosen[0] = low_winner
        if hi<upper:
            upper = hi
            chosen[1] = high_winner
        assert ell<=upper
    def margin(c):
        lam = c*c
        delta = ell*lam-upper-(upper*lam-ell)*penalty
        return (reference[0] if delta>=0 else reference[1])*delta/(lam-1)
    ratio = next(i for i in range(1001,1201) if margin(Fraction(i,1000))>0)
    prime_ratio = next(i for i in range(1001,1201) if ell*i*i>upper*1_000_000)
    lam_prime = Fraction(prime_ratio*prime_ratio,1_000_000)
    prime_margin = reference[0]*(ell*lam_prime-upper)/(lam_prime-1)
    slope = ell-penalty*upper
    assert slope>0
    return dict(prefix_ticks=ticks([ell,upper],1), chosen_lower_upper_bank=chosen,
                exact_ratio_squared_threshold=fraction_pair((upper-penalty*ell)/slope),
                first_certified_ratio_thousandths=ratio,
                prime_only_ratio_thousandths=prime_ratio,
                prime_only_margin_ticks=ticks([prime_margin]*2,1)[0],
                margins_ticks={i:ticks([margin(Fraction(i,1000))]*2,1)[0]
                               for i in (1050,1060,1070,1080,ratio)})


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for certificate generation.')
    ref = factorial_bank(30)[1]
    penalty = Fraction(constants()['combined_penalty_upper'],1_000_000)
    primes = (2,3,5,7,11,13,17)
    tests = [(primes[:6],17)] + [(primes,j) for j in (13,17,18,19)]
    results = {}
    models = []
    for p,j in tests:
        key = f'{prod(p)}_{j}'
        row, model = certify(p,j,ref,penalty,840)
        results[key] = row
        models.append(model)
    joint = envelope_certificate(models,ref,penalty,840)
    joint['ordered_bank_names'] = list(results)
    # An interior interval invariant under every update rules out a narrower
    # bound from more iterations of this same prefix-envelope method.
    lower,upper = Fraction(1051,1000),Fraction(1120,1000)
    bounds = [prefix_envelope(heights,calibration,lower,upper,840)
              for heights,calibration in models]
    guard_lower = max(lo for lo,_ in bounds)
    guard_upper = min(hi for _,hi in bounds)
    assert guard_lower<=lower<=upper<=guard_upper
    lam = Fraction(105,100)*Fraction(105,100)
    guard_deficit = lower*lam-upper-(upper*lam-lower)*penalty
    assert guard_deficit<0
    joint['iteration_guard'] = dict(invariant_ticks=ticks([lower,upper],1),
            one_step_common_ticks=ticks([guard_lower,guard_upper],1),
            unnormalized_margin_numerator=fraction_pair(guard_deficit))
    ops = dict(bareiss_pivots=sum(x['solver']['dimension'] for x in results.values()),
               integer_period_heights=sum(x['period'] for x in results.values()))
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=ops,banks=results,joint_envelope=joint,
                          tick_denominator=1_000_000),indent=2,sort_keys=True))


if __name__=='__main__':
    main()
