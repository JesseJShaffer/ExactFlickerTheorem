"""Exact variational factorial crests and signed FTDM shell projections."""
import json
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt, lcm, prod

from check_margin import constants, division, factorial_anchor, integer_log_interval, shell, source_cutoff, triangular
from check_reciprocal_shell import peel
from crest_comparison import BANKS, TICKS as BLOCK_TICKS, cancelled_prefix, certificate, factorial_bank


TICKS = 1_000_000
LOG_SCALE = 1_000_000_000_000


def fraction_pair(x):
    return [x.numerator, x.denominator]


def solve(matrix, rhs):
    rows = [[Fraction(x) for x in row] + [value] for row, value in zip(matrix, rhs)]
    n = len(rows)
    # The restricted Gram matrix is positive definite, so elimination needs no pivot swaps.
    for i, row in enumerate(rows):
        pivot = row[i]
        assert pivot > 0
        for below in rows[i+1:]:
            factor = below[i]/pivot
            for j in range(i+1,n+1):
                below[j] -= row[j]*factor
            below[i] = 0
    result = [Fraction(0)]*n
    for i in reversed(range(n)):
        result[i] = (rows[i][-1]-sum(rows[i][j]*result[j] for j in range(i+1,n)))/rows[i][i]
    assert all(sum(c*x for c,x in zip(row,result))==value for row,value in zip(matrix,rhs))
    return result


def variational_bank(primes, first):
    supports = {1: frozenset()}
    for p in primes:
        supports.update({d*p:s|{p} for d,s in supports.items()})
    divisors = sorted(supports)
    W = divisors[-1]
    assert first <= next(p for p in (7,11,13,17,19) if p not in primes)
    fixed = {d:Fraction((-1 if len(supports[d])%2 else 1),d) for d in divisors if d<first}
    free = [d for d in divisors if first<=d<W]
    def gram(d,e):
        shared = prod(supports[d]&supports[e])
        return shared*shared-1
    def reduced(d,e):
        return gram(d,e)-gram(d,W)-gram(W,e)+gram(W,W)
    matrix = [[reduced(d,e) for e in free] for d in free]
    rhs = [-sum(fixed[e]*reduced(d,e) for e in fixed) for d in free]
    x = {**fixed, **dict(zip(free,solve(matrix,rhs)))}
    x[W] = -sum(x.values())
    coefficients = {d:d*x[d] for d in divisors}
    den = lcm(*(b.denominator for b in coefficients.values()))
    entries = {d:int(den*b) for d,b in coefficients.items() if b}
    quadratic = sum(x[d]*x[e]*gram(d,e) for d in divisors for e in divisors)/12
    jumps = raster(entries,W)
    heights = [0]
    for jump in jumps[1:]:
        heights.append(heights[-1]+jump)
    assert heights[-1]==0 and jumps[1]==den and not any(jumps[2:first]) and jumps[first]
    mean = Fraction(sum(heights[:-1]),W)
    measured = sum((x-mean)*(x-mean) for x in heights[:-1])/(W*den*den)
    assert quadratic==measured
    result = dict(period=W,first_correction=first,first_jump=fraction_pair(Fraction(jumps[first],den)),
                  crest_variance=fraction_pair(quadratic),normal_equations=len(free),
                  minimum_height=fraction_pair(Fraction(min(heights),den)),
                  maximum_height=fraction_pair(Fraction(max(heights),den)),
                  denominator=den,numerators=entries)
    return (den,entries),result


def raster(coeffs, length):
    jumps = [0]*(length+1)
    for d,b in coeffs.items():
        for j in range(d,length+1,d):
            jumps[j] += b
    return jumps


def series_ticks(a,b):
    lower = 0
    top, bottom = a,b
    for j in range(1,32,2):
        lower += (2*LOG_SCALE*top)//(j*bottom)
        top *= a*a
        bottom *= b*b
    # Sixteen directed roundings and less than one additional tick of tail for a/b <= 1/3.
    assert 3*a<=b and 18*LOG_SCALE < 8*33*prod([3]*33)
    return lower,lower+17


def log_ticks(x):
    k = x.bit_length()-1
    power = 1 << k
    lo,hi = series_ticks(x-power,x+power)
    base_lo,base_hi = series_ticks(1,3)
    return k*base_lo+lo,k*base_hi+hi


def signed_tick_box(value, box):
    lo,hi = box
    return (value*lo,value*hi) if value>=0 else (value*hi,value*lo)


def ticks(box, divider):
    lo,hi = box
    return [lo*TICKS//divider, -((-hi*TICKS)//divider)]


def drift(den, coeffs):
    # The calibration is exactly -sum (b_d/d) log(d) with directed integer log bounds.
    lows, highs = 0,0
    for d,b in coeffs.items():
        lo,hi = signed_tick_box(Fraction(-b,d*den),log_ticks(d))
        lows, highs = lows+lo,highs+hi
    assert 0<lows<=highs and sum(Fraction(b,d) for d,b in coeffs.items())==0
    return [lows,highs]


def gamma_bank(K):
    gamma = cancelled_prefix(K)['weights']
    coeffs = Counter()
    for d,g in gamma.items():
        for v,b in BANKS[30][1].items():
            coeffs[d*v] += g*b
    return (1,{d:b for d,b in coeffs.items() if b}),gamma


def labelled_shell(n, ops):
    low = 2*triangular(n-1)+n
    high = low+2*n
    anchor = factorial_anchor(high)
    _,_,Y = source_cutoff(n)
    profiles,sources = peel(low,high,n,ops)
    ledger = shell(n,sources,set(sources),include_charged=True)
    by_source = defaultdict(list)
    levels = [0,0,0]
    species = Counter()
    z = isqrt(n)
    midpoint_ticks = log_ticks(n+1)
    # Rational upper rounding of the positive singleton-cover weights.
    price = {}
    for x,(small,tail) in enumerate(profiles,low+1):
        full = small + ([(tail,1)] if tail>1 else [])
        factors = [p for p,e in full for _ in range(e)]
        first_strike_distinct = False
        if small and small[0][0]>z and small[0][1]==1:
            p = small[0][0]
            cofactor,zero = division(x,p,anchor)
            assert zero==0 and cofactor<p*p*p
            roof = isqrt(cofactor)
            first = next((q for q in sources[bisect_right(sources,p):bisect_right(sources,roof)]
                          if division(cofactor,q,anchor)[1]==0),None)
            first_strike_distinct = first is not None and roof*roof<cofactor
            ops['first_owner_cofactor_tests'] += 1
        assert first_strike_distinct==(len(factors)==3 and len(full)==3 and factors[0]>z)
        if first_strike_distinct:
            # p_1 > N^(13/20) is the upper cofactor corner in this comparison.
            species['F_cube_corner' if prod([factors[0]]*20)>prod([n]*13) else 'F_wide'] += 1
            ops['incomplete_first_owner_roots'] += 1
            for source in factors:
                if source not in price:
                    price[source] = max(0,81*midpoint_ticks[1]-100*log_ticks(source)[0])
            assert sum(price[source] for source in factors)>=43*midpoint_ticks[1]
            ops['singleton_cover_rows'] += 1
        large = [(p,e) for p,e in full if p>Y]
        count = sum(e for _,e in large)
        assert count<=2
        levels[count] += 1
        for p,_ in large:
            m,r = division(x,p,anchor)
            assert r==0 and p*m==x
            if m>=2:
                by_source[p].append((x,m,count))
    logs = {p:log_ticks(p) for p in by_source}
    for v in (1,2,Y,high):
        a,b = integer_log_interval(v)
        c,d = log_ticks(v)
        # Cross-check enclosures with the independent rational mantissa producer.
        assert Fraction(c,LOG_SCALE)<=b and a<=Fraction(d,LOG_SCALE)
    assert sum(species.values()) == ledger['F']
    return high,anchor,Y,ledger,by_source,logs,levels,dict(species)


def remove_charged(marks, charged):
    # A mark consists of the physical address, cofactor, row multiplicity, and signed weight.
    remaining = [0 if x in charged else value for x,_,_,value in marks]
    removed = 0
    paid = 0
    for (x,_,_,charge) in marks:
        if x not in charged or not charge:
            continue
        unpaid = abs(charge)
        sign = 1 if charge>0 else -1
        for i,value in enumerate(remaining):
            if unpaid and value*sign<0:
                used = min(unpaid,abs(value))
                remaining[i] += sign*used
                unpaid -= used
                paid += used
        removed += sign*unpaid
    assert sum(value for *_,value in marks)==sum(remaining)+removed
    return remaining,removed,paid


def projection(n, physical, bank, ops):
    hi,anchor,Y,ledger,by_source,logs,_,_ = physical
    den,entries = bank
    jumps = raster(entries,hi//(Y+1))
    cal = drift(den,entries)
    cutoff = next(j for j,v in enumerate(jumps) if j>1 and v)
    bins = {k:{i:[0,0] for i in (1,2)} for k in ('raw','rest')}
    ranges = {key:[0,0] for key in ('Y_to_N','above_N','above_N_9_over_8')}
    source_signs = Counter({-1:0,0:0,1:0})
    one_rails = defaultdict(lambda: [0,0])
    unpaired = [0,0]
    used = 0
    examples = {}
    upper_medium = isqrt(isqrt(isqrt(prod([n]*9))))
    heights = [0]
    for jump in jumps[1:]:
        heights.append(heights[-1]+jump)
    for p,rows in by_source.items():
        assert all(m>=cutoff or jumps[m]==0 for _,m,_ in rows)
        if p<=n:
            left,_ = division(hi-2*n,p,anchor)
            right,_ = division(hi,p,anchor)
            net = sum(jumps[m] for _,m,_ in rows)
            assert net==heights[right]-heights[left]
            source_signs[(net>0)-(net<0)] += 1
            assert all(m>n for _,m,_ in rows)
        else:
            assert all(m<=n for _,m,_ in rows)
        marks = [(x,m,count,jumps[m]) for x,m,count in rows if jumps[m]]
        weights,miss,paid = remove_charged(marks,set(ledger['charged_addresses_by_prime'].get(p,())))
        lo,up = signed_tick_box(miss,logs[p])
        unpaired[0] += lo
        unpaired[1] += up
        used += paid
        for (x,m,count,raw),rest in zip(marks,weights):
            for key,c in (('raw',raw),('rest',rest)):
                lo,up = signed_tick_box(c,logs[p])
                box = bins[key][count]
                box[0] += lo
                box[1] += up
                if key=='rest' and count==1:
                    one_rails[m][0] += lo
                    one_rails[m][1] += up
                    interval = ranges['Y_to_N' if p<=n else 'above_N']
                    interval[0] += lo
                    interval[1] += up
                    if p>upper_medium:
                        ranges['above_N_9_over_8'][0] += lo
                        ranges['above_N_9_over_8'][1] += up
            if rest and count not in examples:
                wave,slot = divmod(x,anchor)
                examples[count] = dict(source=p,t_wave=wave,r_slot=slot,u_cof=m,rem=0,weight_units=rest)
        ops['physical_signed_labels'] += len(marks)
    charges = 2*ledger['F']+ledger['Q']
    charge = [v*den*charges for v in log_ticks(hi)]
    residual = [bins['rest'][1][i]+charge[i] for i in (0,1)]
    raw_headroom = [bins['rest'][1][i]+bins['rest'][2][i]+charge[i] for i in (0,1)]
    eligible = [j for j,v in enumerate(jumps) if j>1 and v]
    pos_upper = sum(one_rails[j][1] for j in eligible if jumps[j]>0)
    rail_upper = 0
    paired = 0
    pos_pairs = 0
    at = 0
    while at<len(eligible):
        a = eligible[at]
        b = eligible[at+1] if at+1<len(eligible) else 0
        if jumps[a]*jumps[b]<0:
            net = one_rails[a][1]+one_rails[b][1]
            rail_upper += max(0,net)
            paired += 1
            pos_pairs += net>0
            at += 2
        else:
            rail_upper += max(0,one_rails[a][1])
            at += 1
    assert bins['rest'][1][1]<=rail_upper<=pos_upper
    assert all(ranges['Y_to_N'][i]+ranges['above_N'][i]==bins['rest'][1][i] for i in (0,1))
    divider = n*den*LOG_SCALE
    assert residual[0]<=residual[1]
    return dict(first_correction=cutoff,raw={i:ticks(v,divider) for i,v in bins['raw'].items()},
                residual={i:ticks(v,divider) for i,v in bins['rest'].items()},
                one_factor_source_split={key:ticks(v,divider) for key,v in ranges.items()},
                raw_medium_source_signs=dict(source_signs),
                unmatched=ticks(unpaired,divider),paid_units=used,
                one_plus_debit=ticks(residual,divider),both_plus_debit=ticks(raw_headroom,divider),
                unsigned_one_upper=ticks([pos_upper,pos_upper],divider)[1],
                paired_one_upper=ticks([rail_upper,rail_upper],divider)[1],
                rail_pair_count=paired, pairs_with_positive_upper=pos_pairs,
                normalized_drift=ticks([2*v for v in cal],LOG_SCALE),
                paired_pass=rail_upper+charge[1]<2*cal[0]*n*den,
                one_pass=residual[1]<2*cal[0]*n*den,
                one_headroom=ticks([2*cal[0]*n*den-residual[1],2*cal[1]*n*den-residual[0]],divider),
                placements=examples)


def block_comparison(bank, W, reference, penalty, max_j=420):
    den,entries = bank
    jump = raster(entries,W)
    raw = [0]
    for value in jump[1:]:
        raw.append(raw[-1]+value)
    heights = [Fraction(x,den) for x in raw[:-1]]
    cal = [v/LOG_SCALE for v in drift(den,entries)]
    first = next(j for j in range(2,W+1) if jump[j])
    b = certificate((heights,cal,first),reference,cutoff=max_j)
    ell,upper = (Fraction(b[key],BLOCK_TICKS) for key in ('prefix_lower_ticks','prefix_upper_ticks'))
    threshold = (upper-ell*penalty)/(ell-upper*penalty)
    c = next(c for c in range(101,201) if Fraction(c*c,10000)>threshold)
    lam = Fraction(c*c,10000)
    margin = reference[0]*(ell*lam-upper-(upper*lam-ell)*penalty)/(lam-1)
    assert margin>0
    return dict(crest_span=fraction_pair(max(heights)-min(heights)),
                A_ticks=ticks(cal,1),smallest_certified_hundredth=c,
                ratio_margin_lower_ticks=(margin*BLOCK_TICKS).__floor__(),
                at_109_ticks=b['block_lower_ticks']['109/100'])


def species_constant():
    cells = 4096
    den = 8*cells
    edges = []
    # -log(s)/(s*(1-s)) decreases on [3/8,1/2]. Sum exact directed rectangles.
    dl,du = log_ticks(den)
    for p in range(3*cells,4*cells+1):
        pl,pu = log_ticks(p)
        weight = Fraction(den,p*(den-p))
        edges.append([weight*(dl-pu),weight*(du-pl)])
    low = sum(a.__floor__() for a,_ in edges[1:])
    high = sum(b.__ceil__() for _,b in edges[:-1])
    a,b = log_ticks(2)
    cap = [16*a+8*low,16*b+8*high]
    assert cap[1]*100 < 1449*LOG_SCALE
    top = log_ticks(100)
    terms = [(100,log_ticks(2)),(81,log_ticks(81)),(19,log_ticks(19)),(-100,top)]
    f_bounds = [signed_tick_box(c,box) for c,box in terms]
    F_cap = [Fraction(16*sum(v[i] for v in f_bounds),43) for i in (0,1)]
    # Rational-cut singleton/pair result from Run 33, rescaled from log(N+1) to log(U).
    run33_Q_upper = Fraction(500088364646371,10_000_000_000_000*100)
    combined_cap = F_cap[1]+2*LOG_SCALE*run33_Q_upper
    assert 100*combined_cap < 870*LOG_SCALE
    return dict(rectangle_cells=cells,quadruple_integral_ticks=ticks([low,high],LOG_SCALE),
                two_smallest_combined_enclosure=ticks(cap,LOG_SCALE),
                weighted_F_charge_enclosure=ticks(F_cap,LOG_SCALE),
                Run33_Q_normalized_upper=fraction_pair(run33_Q_upper),
                best_combined_upper=ticks([combined_cap,combined_cap],LOG_SCALE)[1])


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for certificate generation.')
    ops = Counter()
    banks = {str(W):data for W,data in BANKS.items()}
    optimizers = {}
    for primes,j0 in (((2,3,5),7),((2,3,5,7),11),((2,3,5,7,11),13),((2,3,5,7,11,13),17)):
        W = prod(primes)
        variants = [j0] if W not in (30,210) else [j0-1,j0]
        for first in variants:
            key = f'variance_{W}_{first}'
            banks[key],optimizers[key] = variational_bank(primes,first)
            ops['variance_period_reads'] += W
    gamma_weights = {}
    for K in (6,30,64):
        key = f'gamma_{K}'
        banks[key], gamma_weights[K] = gamma_bank(K)
    reference = factorial_bank(30)[1]
    penalty = Fraction(constants()['combined_penalty_upper'],1_000_000)
    block = {key:block_comparison(bank,int(key.split('_')[1] if '_' in key else key),reference,penalty)
             for key,bank in banks.items() if not key.startswith('gamma_')}
    examples = {}
    for n in (394,1000,4000,14400,48925):
        physical = labelled_shell(n,ops)
        examples[n] = dict(Y=physical[2],factor_counts=physical[-2],first_owner_bands=physical[-1],F=physical[3]['F'],
                           Q=physical[3]['Q'], banks={name:projection(n,physical,bank,ops)
                                                    for name,bank in banks.items()})
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=dict(ops),tick_denominator=TICKS,
                          variational_banks=optimizers,dirichlet_weights=gamma_weights,shells=examples,
                          pointwise_species_constant=species_constant(),block_comparison=block),
                     indent=2,sort_keys=True))


if __name__=='__main__':
    main()
