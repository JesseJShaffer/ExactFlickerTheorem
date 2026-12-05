"""Rational dual certificates for coupled factorial blocks with interval capacities."""
import json
from bisect import insort
from fractions import Fraction
from itertools import pairwise
from pathlib import Path

from check_bareiss_crests import crest_profile
from check_crest_energy import LOG_SCALE, drift, fraction_pair
from check_margin import constants
from crest_comparison import BANKS, TICKS, factorial_bank, outward

CUTOFF = 840
PREFIX_BANKS = ('30030_17', '510510_13', '510510_17', '510510_19', '2310')
PAIR_BANKS = ('30030_17', '510510_17', '510510_19')


def trim_slopes(slopes, width, from_bottom):
    paid = Fraction(0)
    last = None
    index = 0 if from_bottom else -1
    while width:
        price, capacity = slopes[index]
        used = min(width, capacity)
        if used == capacity:
            slopes.pop(index)
        else:
            slopes[index] = price, capacity-used
        paid += price*used
        width -= used
        last = price
    return paid,last


def dual_lower_bound(costs, limits, prices):
    """Recheck a certificate by the rational prefix summation identity."""
    assert len(costs) == len(limits) == len(prices)-1 and prices[-1] == 0
    value = Fraction(0)
    for w,(capacity,lower,upper),(price,next_price) in zip(costs,limits,pairwise(prices)):
        change = price-next_price
        value += min(0,w-price)*capacity+min(change*lower,change*upper)
    return value


def capacity_minimum(costs, limits):
    """Carry the convex cost over each feasible next prefix as sorted slope intervals."""
    lower = upper = base_cost = Fraction(0)
    slopes = []
    removed_slopes = []
    for cost,(capacity,lo,hi) in zip(costs,limits):
        insort(slopes,(cost,capacity),key=lambda segment:segment[0])
        upper += capacity
        next_lower,next_upper = max(lo,lower),min(hi,upper)
        assert next_lower<=next_upper
        paid,lower_price = trim_slopes(slopes,next_lower-lower,True)
        _,upper_price = trim_slopes(slopes,upper-next_upper,False)
        lower,upper = next_lower,next_upper
        base_cost += paid
        removed_slopes.append((lower_price,upper_price))
    optimum = base_cost+sum(price*width for price,width in slopes if price<0)
    reversed_prices = [Fraction(0)]
    for lower_price,upper_price in reversed(removed_slopes):
        price = reversed_prices[-1]
        if lower_price is not None:
            price = max(price,lower_price)
        if upper_price is not None:
            price = min(price,upper_price)
        reversed_prices.append(price)
    prices = list(reversed(reversed_prices))
    assert dual_lower_bound(costs,limits,prices)==optimum
    return optimum,prices


def price_changes(prices):
    return [[i,fraction_pair(price)] for i,price in enumerate(prices)
            if i==0 or price!=prices[i-1]]


def load_banks(previous, reference):
    banks = {}
    for name in PREFIX_BANKS:
        if name == '2310':
            W = 2310
            den,coefficients = BANKS[W]
        else:
            row = previous['banks'][name]
            W = row['period']
            den = row['coefficient_denominator']
            coefficients = {int(d):b for d,b in row['coefficient_numerators'].items()}
        assert len(coefficients)<=128
        heights,_,_,_ = crest_profile(W,den,coefficients,CUTOFF)
        dl,du = drift(den,coefficients)
        banks[name] = heights,(dl/(LOG_SCALE*reference[1]),du/(LOG_SCALE*reference[0]))
    return banks


def height_interval(heights, q, scale):
    j = scale//q
    if j<=CUTOFF:
        return heights[j],heights[j]
    return heights[-2],heights[-1]


def prefix_problem(bank):
    heights,cal = bank
    cuts = sorted({Fraction(0)}|{Fraction(1,j) for j in range(1,CUTOFF+2)})
    lower,upper = [],[]
    for a,b in pairwise(cuts):
        lo,hi = height_interval(heights,(a+b)/2,1)
        lower.append(1-hi)
        upper.append(1-lo)
    return cuts,lower,upper,cal


def paired_problem(left, right, scale):
    cuts = sorted({Fraction(0)}|{t/j for t in (Fraction(1),scale) for j in range(1,CUTOFF+2)})
    lower,upper = [],[]
    for a,b in pairwise(cuts):
        q = (a+b)/2
        lo,hi = height_interval(left[0],q,1)
        other_lo,other_hi = height_interval(right[0],q,scale)
        block = int(1<q<=scale)
        lower.append(block+lo-other_hi)
        upper.append(block+hi-other_lo)
    left_cal,right_cal = left[1],right[1]
    return cuts,lower,upper,(scale*right_cal[0]-left_cal[1],scale*right_cal[1]-left_cal[0])


def certify(problem, ell, upper, cap, measured):
    cuts,low_costs,high_costs,cal = problem
    limits = [(cap*(b-a),ell*b,upper*b) for a,b in pairwise(cuts)]
    low,low_dual = capacity_minimum(low_costs,limits)
    high,high_dual = capacity_minimum([-cost for cost in high_costs],limits)
    measured['paired_floor_grid_cells'] += len(limits)
    measured['rational_duals_checked'] += 2
    return (outward(cal[0]+low),outward(cal[1]-high,True)),(low_dual,high_dual)


def extremal_certificates(solved):
    lower_key = max(solved,key=lambda key:solved[key][0][0])
    upper_key = min(solved,key=lambda key:solved[key][0][1])
    lo,low_dual = solved[lower_key][0][0],solved[lower_key][1][0]
    hi,high_dual = solved[upper_key][0][1],solved[upper_key][1][1]
    return (lo,hi),dict(lower_bank=lower_key,upper_bank=upper_key,
                        lower_prices=price_changes(low_dual),upper_prices=price_changes(high_dual))


def enclosure_ticks(lo,hi):
    return [(lo*TICKS).__floor__(),(hi*TICKS).__ceil__()]


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for certificate generation.')
    prior = json.loads(Path(__file__).with_name('receipt_bareiss_crests.json').read_text())
    reference = factorial_bank(30)[1]
    density_cap = 2/reference[0]
    penalty = Fraction(constants()['combined_penalty_upper'],1_000_000)
    banks = load_banks(prior,reference)
    initial = prior['joint_envelope']['prefix_ticks']
    ell,upper = (Fraction(t,prior['tick_denominator']) for t in initial)
    measured = dict(paired_floor_grid_cells=0,rational_duals_checked=0)
    problems = {k:prefix_problem(model) for k,model in banks.items()}
    refinements = []
    for _ in range(16):
        solved = {k:certify(problem,ell,upper,density_cap,measured) for k,problem in problems.items()}
        (lo,hi),dual = extremal_certificates(solved)
        ell,upper = max(ell,lo),min(upper,hi)
        assert ell<=upper
        refinements.append(dict(enclosure_ticks=enclosure_ticks(ell,upper),certificate=dual))

    widths = {}
    for numerator in (1030,1034,1035,1040,1045,1050):
        ratio = Fraction(numerator,1000)
        scale = ratio*ratio
        solved = {}
        for a in PAIR_BANKS:
            for b in PAIR_BANKS:
                solved[a+'/'+b] = certify(paired_problem(banks[a],banks[b],scale),
                                         ell,upper,density_cap,measured)
        (lo,hi),dual = extremal_certificates(solved)
        net = lo-penalty*hi
        normal = (reference[0] if net>=0 else reference[1])*net/(scale-1)
        widths[numerator] = dict(scale=fraction_pair(scale),paired_interval_ticks=enclosure_ticks(lo,hi),
                                 net_lower_ticks=(net*TICKS).__floor__(),
                                 normalized_margin_lower_ticks=(normal*TICKS).__floor__(),
                                 certificate=dual)
    assert widths[1035]['net_lower_ticks']>0 and widths[1050]['net_lower_ticks']>0
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=measured,cutoff=CUTOFF,
                          tick_denominator=TICKS,density_cap=fraction_pair(density_cap),
                          reference_bounds=[fraction_pair(v) for v in reference],
                          input_prefix=enclosure_ticks(*(Fraction(t,prior['tick_denominator']) for t in initial)),
                          species_penalty=fraction_pair(penalty),prefix_refinements=refinements,blocks=widths),
                     indent=2,sort_keys=True))


if __name__=='__main__':
    main()
