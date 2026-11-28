"""Exact outward enclosures for the prime Laguerre test. Run with python3 -B."""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import json
from math import ceil, comb, factorial, floor, isqrt
from pathlib import Path

from signed_lobe_packet import B as PI_SCALE, pibox
from smooth_flicker_replay import character

HERE = Path(__file__).resolve().parent
UNIT = 1 << 144
ZERO = (0, 0)
ONE = (UNIT, UNIT)
DEPTH = 8
WAVE = 210
SPLIT = 71 * WAVE
END = 143 * WAVE
FAMILIES = {1: 'xi', 4: 'chi4', 12: 'chi12'}


def enc(x):
    return floor(x * UNIT), ceil(x * UNIT)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def times(x, n):
    return tuple(sorted((x[0] * n, x[1] * n)))


def sub(x, y):
    return add(x, times(y, -1))


def divide(x, n):
    assert n > 0
    return x[0] // n, -((-x[1]) // n)


def mul(x, y):
    corners = [a * b for a in x for b in y]
    return min(corners) // UNIT, -((-max(corners)) // UNIT)


def floor_root(n, degree):
    lo, hi = 0, 1 << ((n.bit_length()+degree-1)//degree)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**degree <= n:
            lo = mid
        else:
            hi = mid
    assert lo**degree <= n < (lo+1)**degree
    return lo


def decimal_grid(x, digits=10):
    return [floor(Q(x[0] * 10**digits, UNIT)), ceil(Q(x[1] * 10**digits, UNIT))]


def small_log(x):
    # 2 atanh((x-1)/(x+1)); the uniformly bounded omitted tail starts at 101.
    assert 1 <= x <= 2
    z = enc((x - 1) / (x + 1))
    square = mul(z, z)
    term, total = z, ZERO
    for j in range(50):
        total = add(total, divide(term, 2*j + 1))
        term = mul(term, square)
    return add(times(total, 2), (0, ceil(Q(9 * UNIT, 4 * 101 * 3**101))))


LOG2 = small_log(Q(2))


@lru_cache(None)
def logarithm(x):
    x = Q(x)
    shift = x.numerator.bit_length() - x.denominator.bit_length()
    reduced = x / Q(2)**shift
    if reduced < 1:
        shift -= 1
        reduced *= 2
    return add(times(LOG2, shift), small_log(reduced))


def laguerre(x):
    terms = [ONE, times(x, -1)]
    for n in range(1, DEPTH):
        numerator = sub(mul(sub(times(ONE, 2*n), x), terms[n]), times(terms[n-1], n-1))
        terms.append(divide(numerator, n+1))
    return terms


def integral_tail(m):
    # Integral from m to infinity via the elementary incomplete gamma polynomial.
    log_m = logarithm(m)
    partials, power = [ONE], ONE
    for j in range(1, DEPTH + 1):
        power = divide(mul(power, log_m), j)
        partials.append(add(partials[-1], power))
    tail = [divide(ONE, m)]
    for k in range(1, DEPTH + 1):
        total = ZERO
        for j in range(1, k + 1):
            total = add(total, times(partials[j], (-3)**j * comb(k-1, j-1)))
        tail.append(divide(total, m))
    return tail


def physical_powers():
    owners = list(range(END + 1))
    for p in range(2, isqrt(END) + 1):
        if owners[p] == p:
            for m in range(p*p, END + 1, p):
                if owners[m] == m:
                    owners[m] = p
    primes = [p for p in range(2, END + 1) if owners[p] == p]
    address_rows = []
    for m in range(2, END + 1):
        p = owners[m]
        rem, exponent = m, 0
        while rem % p == 0:
            rem //= p
            exponent += 1
        if rem == 1:
            t, r = divmod(m, WAVE)
            u, remainder = divmod(m, p)
            assert WAVE*t + r == p*u + remainder == m and remainder == 0
            address_rows.append((m, p, exponent, t, r, u, remainder))
    independent = []
    for p in primes:
        m, exponent = p, 1
        while m <= END:
            independent.append((m, p, exponent))
            m *= p
            exponent += 1
    assert sorted(independent) == [row[:3] for row in address_rows]
    return address_rows, primes


def higher_power_budget(primes):
    # Uniform Hardy-infinity norm on Re(s)>1/2. The tail uses all integers.
    head = 0
    for p in primes:
        root = isqrt(p * UNIT**2)
        head += ceil(Q(logarithm(p)[1] * UNIT, p*(root-UNIT)))
    tail = ceil(Q((2*logarithm(END)[1]+4*UNIT)*UNIT, isqrt(END*UNIT**2)-UNIT))
    assert head + tail < 3*UNIT
    return decimal_grid((head+tail,head+tail))[1]


def theta_strength(q, packet):
    # 2 H(0) = 6 F'(9/4)/F(9/4), independently from positive physical theta moments.
    x = Q(9, 4)
    s = 5 if q == 4 else 4
    y = (s-Q(1, 2))**2
    b = (s + int(q == 4))//2
    upper = Q(q, 3)**b * factorial(b-1) * (1 + Q(1, 2**s)*(1+Q(2, s-1)))
    if q == 1:
        upper *= Q(s*(s-1), 2)
    count = 32
    f = [Q(0), Q(0)]
    deriv = f.copy()
    for k, (lo, hi, err) in enumerate(packet['moments'][FAMILIES[q]][:count]):
        assert 0 < lo - err <= hi + err
        for side, c in enumerate((lo-err, hi+err)):
            term = Q(c, packet['scale'] * factorial(k)) * x**k
            f[side] += term
            deriv[side] += k * term / x
    tail = upper * (x/y)**count
    assert (count+1)*x < count*y
    f[1] += tail
    deriv[1] += count * tail / x
    return floor(6*deriv[0]/f[1]*UNIT), ceil(6*deriv[1]/f[0]*UNIT)


def cayley_powers(exponent, order):
    # (1-v²)y' = 2*exponent*y for y = ((1+v)/(1-v))**exponent.
    coefficients = [1, 2*exponent]
    for k in range(1, order):
        numerator = 2*exponent*coefficients[k] + (k-1)*coefficients[k-1]
        value, rest = divmod(numerator, k+1)
        assert rest == 0
        coefficients.append(value)
    return coefficients


def toeplitz_positive(moments, shift):
    # Rational Levinson recursion, with pivot values represented as integer ratios.
    v = moments[0] - shift
    if v <= 0:
        return False
    previous = []
    for k in range(1, len(moments)):
        residual = moments[k] - sum(c*moments[k-j] for j,c in enumerate(previous, 1))
        reflect = Q(residual, v)
        if abs(reflect) >= 1:
            return False
        previous = [a-reflect*b for a,b in zip(previous, reversed(previous))]+[reflect]
        v *= 1 - reflect**2
    return True


def check_integer_pivots(moments, shift):
    """Verify Sylvester's criterion independently by fraction-free elimination."""
    n = len(moments)
    matrix = [[moments[abs(i-j)] - (shift if i == j else 0)
               for j in range(n)] for i in range(n)]
    previous = 1
    for k in range(n):
        pivot = matrix[k][k]
        assert pivot > 0
        for i in range(k+1, n):
            for j in range(k+1, n):
                entry = pivot*matrix[i][j] - matrix[i][k]*matrix[k][j]
                matrix[i][j], remainder = divmod(entry, previous)
                assert remainder == 0
        previous = pivot


def cayley_gram(q, packet, order=16):
    # Interval quotient of 2(s-1/2) F' / F at the Euler anchor.
    x = Q(9, 4)
    s = 15 if q == 4 else 14
    y = (s-Q(1, 2))**2
    b = (s + int(q == 4))//2
    upper = Q(q, 3)**b * factorial(b-1) * (1+Q(1, 2**s)*(1+Q(2,s-1)))
    if q == 1:
        upper *= Q(s*(s-1), 2)
    moments = packet['moments'][FAMILIES[q]]
    cutoff = len(moments)
    assert cutoff == 73 and 9*(cutoff+1) < y*cutoff
    numerator = [[Q(0), Q(0)] for _ in range(order+1)]
    denominator = [[Q(0), Q(0)] for _ in range(order+1)]
    for j, (lo, hi, err) in enumerate(moments):
        coeffs = (Q(max(lo-err, 0), packet['scale']*factorial(j)), Q(hi+err, packet['scale']*factorial(j)))
        power = cayley_powers(2*j, order)
        deriv = cayley_powers(2*j-1, order) if j else [0]*(order+1)
        for side, value in enumerate(coeffs):
            assert value >= 0
            base = value*x**j
            for k in range(order+1):
                denominator[k][side] += base*power[k]
                numerator[k][side] += (3*j/x)*base*deriv[k]
    for k in range(order+1):
        tail = 3**k * upper * (9/y)**cutoff
        denominator[k][1] += tail
        numerator[k][1] += 6*cutoff*tail/9
    # Outward rounding at 320 bits keeps later exact matrix operations inexpensive.
    scale = 1 << 320
    logs = []
    for k in range(order+1):
        lo, hi = numerator[k]
        for j in range(1, k+1):
            products = [a*b for a in denominator[j] for b in logs[k-j]]
            lo -= max(products)
            hi -= min(products)
        quotients = [a/b for a in (lo,hi) for b in denominator[0]]
        logs.append((Q(floor(min(quotients)*scale),scale), Q(ceil(max(quotients)*scale),scale)))
    intervals = [(2*logs[0][0], 2*logs[0][1]), *logs[1:]]
    # Integer midpoint at twice the working scale. Every row error is bounded by the sum norm.
    assert all((l*scale).denominator == (h*scale).denominator == 1 for l,h in intervals)
    mids = [((l+h)*scale).numerator for l,h in intervals]
    widths = [((h-l)*scale).numerator for l,h in intervals]
    for size in range(1, order+2):
        debit = size*max(widths[:size])
        if not toeplitz_positive(mids[:size], debit):
            break
    else:
        size += 1
    maximum = size-1
    assert maximum >= 3
    cost = maximum*max(widths[:maximum])
    # Display an independently reproducible positive dyadic lower eigenvalue.
    low, high = 0, (mids[0]-cost).bit_length()
    assert toeplitz_positive(mids[:maximum], cost+1)
    while high-low > 1:
        mid = (low+high)//2
        if toeplitz_positive(mids[:maximum], cost+(1 << mid)):
            low = mid
        else:
            high = mid
    extra = 1 << low
    check_integer_pivots(mids[:maximum], cost + extra)
    errors = max(h-l for l,h in intervals)
    assert all(max(abs(l),abs(h)) < intervals[0][0] for l,h in intervals[1:])
    gap = intervals[0][0] - max(max(abs(l),abs(h)) for l,h in intervals[1:])
    gap_low = floor(gap*10**10)
    assert gap_low > 0
    return dict(order=order, separation_gap_lower_units_e10=gap_low, strict_scalar_tests=order, positive_matrix_size=maximum,
                lambda_lower_power_of_two=extra.bit_length()-1-321,
                max_coefficient_width_upper=str(Q(ceil(errors*10**44),10**44)),
                last_coefficient_units_e10=[floor(logs[-1][0]*10**10),ceil(logs[-1][1]*10**10)])


def height_prefix(q, mass_upper):
    """Evaluate the published-height consequence using opposite outward log endpoints."""
    height = {1: Q(3*10**12), 4: Q(25_000_000), 12: Q(10**8,12)}[q]
    log_upper = Q(logarithm(q*height)[1],UNIT)
    assert logarithm(q*height)[0] > 15*UNIT and height >= 8_000_000
    assert logarithm(q*(height+2)/7)[0] > 2*UNIT
    room = (1 - Q(mass_upper,10**10))*height/(12*(1+log_upper))
    assert room > 1
    log_floor = Q(logarithm(room)[0],UNIT)
    last = floor(2*height**2*log_floor/3)
    assert Q(3*(last-1),2*height**2) < log_floor
    return dict(verified_height=str(height), unit_threshold_through_order=last)


def euler_strength(q, primes):
    pi_lo, pi_hi = pibox()
    logpi = logarithm(Q(pi_lo, PI_SCALE))[0], logarithm(Q(pi_hi, PI_SCALE))[1]
    n = 1024
    h = enc(sum((Q(1, i) for i in range(1, n+1)), Q()))
    g = sub(h, logarithm(n))
    gamma = g[0] - UNIT//n, g[1]
    result = sub(sub(logarithm(q), logpi), gamma)
    if q == 4:
        result = add(result, sub(times(ONE, 2), times(LOG2, 2)))
    if q == 1:
        result = add(result, times(ONE, 3))
    for p in primes:
        sign = character(q, p)
        if sign:
            result = sub(result, divide(times(logarithm(p), 2*sign), p*p-sign))
    tail = divide(times(add(logarithm(END), ONE), 4), END)[1]
    return add(result, (-tail, tail))


def run():
    rows, primes = physical_powers()
    packet_bytes = (HERE/'signed_lobe_packet.json').read_bytes()
    packet = json.loads(packet_bytes)
    shapes = {}
    for m, p, e, *_ in rows:
        polynomials = laguerre(times(logarithm(p), 3*e))
        shapes[m] = [divide(mul(logarithm(p), value), m*m) for value in polynomials]
    tails = {m: integral_tail(m) for m in (1, SPLIT, END)}
    for k, interval in enumerate(tails[1]):
        exact = (1 if k == 0 else -3*(-2)**(k-1)) * UNIT
        assert interval[0] <= exact <= interval[1]
    families = {}
    for q, name in FAMILIES.items():
        # First index selects the two anchored physical children; second selects v_p(m).
        groups = [[[ZERO for _ in range(DEPTH+1)] for _ in range(3)] for _ in range(2)]
        counts = [[0]*3 for _ in range(2)]
        rails = {}
        for m, p, e, *_ in rows:
            sign = character(q, p)**e
            if sign == 0:
                continue
            side, species = int(m > SPLIT), min(e, 3)-1
            counts[side][species] += 1
            key = (side, species, '2' if p == 2 else str(p % 4), m % 4, sign)
            rails[key] = rails.get(key, 0)+1
            for k, value in enumerate(shapes[m]):
                groups[side][species][k] = add(groups[side][species][k], times(value, sign))
        ledger = []
        k1_full = None
        for k in range(DEPTH+1):
            continuum = ZERO
            if q == 1:
                continuum = sub(tails[1][k], tails[END][k])
            c = divide(times(ONE, 1 if k == 0 else 2*(-1)**k), 3)
            head = [add(groups[0][j][k], groups[1][j][k]) for j in range(3)]
            corrected = add(sub(head[0], continuum), c)
            if k == 1:
                log_x = logarithm(END)
                remainder = add(add(mul(log_x,log_x),times(log_x,2)),times(ONE,2))
                if q == 1:
                    remainder = add(remainder,add(log_x,ONE))
                debit = divide(times(remainder,3),END)[1]
                k1_full = add(corrected,(-debit,debit))
            whole = add(add(sub(head[0], continuum), head[1]), head[2])
            residual = sub(add(head[1], head[2]), c)
            direct = ZERO
            for lo, hi, child in ((1, SPLIT, 0), (SPLIT, END, 1)):
                piece = groups[child][0][k]
                if q == 1:
                    piece = sub(piece, sub(tails[lo][k], tails[hi][k]))
                direct = add(direct, piece)
            assert max(corrected[0], add(direct,c)[0]) <= min(corrected[1], add(direct,c)[1])
            recon = add(corrected, residual)
            assert max(whole[0], recon[0]) <= min(whole[1], recon[1])
            ledger.append([decimal_grid(v) for v in (corrected, head[1], head[2], whole)])
        physical, theta = euler_strength(q, primes), theta_strength(q, packet)
        assert physical[0] <= theta[0] <= theta[1] <= physical[1]
        assert max(map(abs,k1_full)) < theta[0]
        assert all(b-a <= 2 for row in ledger for a,b in row)
        families[name] = dict(counts=counts, laguerre=ledger,
                              theta_2H0=decimal_grid(theta), euler_2H0=decimal_grid(physical),
                              complete_single_prime_k1=decimal_grid(k1_full),
                              cayley_gram=cayley_gram(q, packet),
                              height_transfer=height_prefix(q, decimal_grid(theta)[1]),
                              source_rails=[[ *key, count] for key,count in sorted(rails.items())])
    # Sharp physical support matters. Round 23^n upward to the next complete 210-wave.
    # On |v|=4/25, sigma_min=46/29 and sigma_min-1=17/29.
    assert 25**29 < 4**29*23**17
    # Check the elementary log bound used for the numerical schedule.
    assert logarithm(23)[1] < enc(Q(314,100))[0]
    scheduled = {}
    for n in (1,2,3):
        x = WAVE * ((23**n + WAVE - 1)//WAVE)
        assert x <= END
        last = n - n.bit_length() + 1
        x_tail = integral_tail(x)
        budget = []
        eta = Q(17,29)
        inverse = Q(1,floor_root(x**17,29))
        debit = Q(25,4)**n * inverse * ((Q(logarithm(x)[1],UNIT)+1)/eta+1/eta**2)
        for q, name in FAMILIES.items():
            values = []
            for k in range(last,n+1):
                value = divide(times(ONE, 2*(-1)**k), 3)
                for p in primes:
                    if p > x:
                        break
                    value = add(value,times(shapes[p][k], character(q,p)))
                if q == 1:
                    value = sub(value,sub(tails[1][k],x_tail[k]))
                values.append(decimal_grid(value))
            # Both signs have zero clipped excess over S after the certified debit.
            s_lower = families[name]['theta_2H0'][0]
            assert max(map(abs,values[-1])) < s_lower + 10**10 * debit
            budget.append([name,values])
        scheduled[n] = dict(end=x, orders=[last,n], intervals=budget,
                            debit_upper_units_e10=ceil(debit*10**10), both_signed_Q_prefix=0)
    # Log derivative of 1+4v². Even coefficients vanish, a neighboring coefficient detects both poles.
    toy = [0 if k%2 == 0 else 8*(-4)**((k-1)//2) for k in range(61)]
    assert all(max(abs(x) for x in toy[n-1:n+1]) >= 2**n for n in range(1,61))
    # Normalized conjugate-pole control has both signs in every four successive orders.
    for first in range(0, len(toy)-3):
        block = [Q(toy[k], 2**k) for k in range(first,first+4)]
        assert block.count(4) == block.count(-4) == 1
    return dict(cube_up_norm_upper_units_e10=higher_power_budget(primes),
                two_sided_excursion_windows=len(toy)-3, short_schedule=scheduled, wave=WAVE, endpoints=[1,SPLIT,END], orders=[0,DEPTH], integer_scale=10**10,
                ledger_columns=['corrected_single_prime','square','power_ge_3','all_minus_continuum'],
                count_columns=['prime','square','power_ge_3'], rail_columns=['child','species_index','owner_mod4_or_2','physical_mod4','character','count'],
                source_rows_sha256=sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(),
                theta_packet_sha256=sha256(packet_bytes).hexdigest(), families=families,
                finite_tail_schedule={str(n):str(Q(3**n*(28*n+20), 2**(5*n//2))) for n in (8,16,32,64,128)},
                two_pole_guard_through=60)


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True, separators=(',', ':')))
