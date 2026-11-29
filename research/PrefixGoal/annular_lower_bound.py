"""Directed annular real-zero credits from the original reflected theta packets."""
import json
from bisect import bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import ceil, factorial, floor
from pathlib import Path

from signed_lobe_packet import B, pibox
from tilted_zero_count import NAMES, UNIT, logq, theta_grid, wave_sum
from zero_product_margins import floor_log2, radial_excess, triangle_budget


PI_LO, PI_HI = (Q(x, B) for x in pibox())
MICRO = 10**6
WINDOWS = ((24, 48), (48, 96), (96, 192), (110, 220),
           (192, 220), (200, 220), (204, 220), (208, 220), (212, 220), (216, 220))


@lru_cache(None)
def ln(x):
    lo, hi = logq(x)
    return Q(lo, UNIT), Q(hi, UNIT)


def conductor_log(q, height):
    return ln(q*height/(2*PI_HI))[0], ln(q*height/(2*PI_LO))[1]


def euler_allowance(height, k, per_angle):
    def bound(m):
        return Q(1, 2**m)*(1+Q(2, m-1))
    minimum = (k+3*height)//(2*k)
    if not per_angle:
        return bound(minimum)
    total = Q(0)
    for index in range((k+1)//2):
        m = max(minimum, (k+2*(2*index+1)*height)//(2*k))
        copies = 1 if 2*index+1 == k else 2
        total += copies*bound(m)
    return total/k


def lower_error(q, height, k, conductor, per_angle):
    """The refined H6 comparison pairs the beta and 1-beta sources."""
    b = Q(3 if q == 4 else 1, 4)
    u = Q(height, 2)
    v = b/u
    gamma = Q(1, 3*height) + abs(b-Q(1, 2))*v + (u+abs(b-Q(1, 2)))*v*v/(2*(1-v))
    pole = Q(q == 1, 4*height**2-1)
    euler = euler_allowance(height, k, per_angle)
    curvature = max(abs(x-1) for x in conductor) + 2 + PI_HI/2
    quadrature = height*PI_HI**2*curvature/(48*k*k)
    h6_upper = 2*ln(Q(q*(height+4), 3))[1]
    displacement = Q(2*height*height, k*(2*k-1))
    comparison = (max(Q(9), displacement)/10 if per_angle
                  else max(Q(19, 2), displacement)/5)
    return gamma + pole + euler + quadrature + comparison*h6_upper/k


@lru_cache(None)
def best_error(q, height, upper, per_angle):
    conductor = conductor_log(q, height)
    def error(k):
        if upper:
            raw = radial_excess(q, height, k, conductor[1])
            if per_angle:
                raw += euler_allowance(height, k, True)-euler_allowance(height, k, False)
            return raw
        return lower_error(q, height, k, conductor, per_angle)
    return min((error(k), k) for k in range(3, height//2+1))


def main_increment_upper(q, low, high):
    """The additive conductor constant cancels before any enclosure."""
    ratio = ln(Q(high, low))
    base = ((high-low)*(conductor_log(q, low)[1]-2) + high*ratio[1])
    lead = max(base/PI_LO, base/PI_HI)
    phase = Q(3 if q == 4 else 1, 4) - Q(1, 2) + 2*int(q == 1)
    return lead + max(phase*x for x in ratio)


def physical_brackets(samples, mesh, limit, cut_heights):
    brackets = []
    previous_sign = 0
    previous_site = 0
    nodes = {}
    largest_gap = Q(0)
    gaps = {}
    cuts = {mesh*t for t in cut_heights}
    for site in range(limit*mesh+1):
        value = wave_sum(Q(site, 2*mesh), samples)
        sign = (value > (B >> 285)) - (value < -(B >> 285))
        if site in cuts:
            nodes[site//mesh] = sign
        if sign:
            largest_gap = max(largest_gap, Q(site-previous_site, mesh))
            if previous_sign and sign != previous_sign:
                brackets.append((Q(previous_site, mesh), Q(site, mesh)))
            previous_sign, previous_site = sign, site
        if site in cuts:
            gaps[site//mesh] = largest_gap
    return brackets, nodes, gaps


def window(q, low, high, brackets, nodes):
    outer_err, outer_k = best_error(q, high, True, True)
    inner_err, inner_k = best_error(q, low, False, True)
    total = main_increment_upper(q, low, high) + outer_err + inner_err
    weight_lo = 2*ln(Q(high, low))[0]
    prefix = sum(right <= low for _, right in brackets)
    # Keeping the two groups disjoint from the split makes the prefix census valid
    # even when a split node has unresolved sign.
    active = [right for left, right in brackets if low <= left and right <= high]
    tail_credit = 2*sum(ln(high/right)[0] for right in active)
    lower = prefix*weight_lo + tail_credit
    residual = total-lower
    coarse = (best_error(q, high, True, False)[0]+best_error(q, low, False, False)[0]
              -outer_err-inner_err)
    assert coarse >= 0
    # With a deficit below j units, at most j-1 zero units inside the
    # inner disk can be absent from this assignment of real witnesses.
    unit_cap = floor(residual/weight_lo)
    assert residual >= 0
    signed_ends = bool(nodes[0] and nodes[low])
    if signed_ends:
        assert nodes[0]*nodes[low] == (-1)**prefix
    parity_cap = unit_cap-unit_cap%2 if signed_ends else unit_cap
    return dict(T=low, H=high, k_inner=inner_k, k_outer=outer_k,
                prefix=prefix, later_brackets=len(active),
                real_increment_lower=floor(lower*MICRO),
                total_increment_upper=ceil(total*MICRO),
                residual_upper=ceil(residual*MICRO),
                unpaired_uniform_angle_margin_lower=floor((2*weight_lo-residual-coarse)*MICRO),
                pair_margin_lower=floor((2*weight_lo-residual)*MICRO),
                prefix_required_for_pair_exclusion=floor((total-tail_credit)/weight_lo)-1,
                missing_inner_units_upper=unit_cap, both_endpoint_signs_strict=signed_ends,
                missing_inner_units_after_parity=parity_cap)


def guardrails():
    # Two omitted units already inside the inner boundary saturate the test.
    low, high = 6, 12
    def factor(s):
        return max(Q(1), Q(high)/s)/max(Q(1), Q(low)/s)
    assert factor(2)*factor(4) == Q(high, low)**2
    assert factor(2) == factor(low) == Q(high, low)
    assert factor(high) == 1 and 1 < factor(8) < factor(low)
    # Adding an old root only to the outer snapshot overcredits the increment.
    assert Q(high, 2) > factor(2)
    # Compare the binomial envelope on both sides, including coincidence.
    for k in (3, 5, 24):
        for x in (Q(1, 4), Q(3, 4), Q(1), Q(9, 8), Q(7)):
            assert min(x, 1/x)**(2*k)*(1+k*(2*k-1)*(x-1)**2) <= 1
    # A close pair in the constant-weight prefix contributes 2*gap/step
    # sign changes. A missing pair in one mesh cell fits the uncertainty bound.
    pair = [(Q(4), Q(4)), (Q(17, 4), Q(17, 4))]
    for step in (Q(1), Q(1, 2), Q(1, 4), Q(1, 8)):
        lo, hi = correlation(8, 16, step, pair, Q(0))
        exact = [4*y*min(Q(1), Q(1, 4)/step) for y in ln(2)]
        assert max(lo, exact[0]) <= min(hi, exact[1])
    _, unresolved_hi = correlation(8, 16, Q(1), [], Q(1, 4))
    assert unresolved_hi >= ln(2)[0]


def refine(brackets, samples, cap):
    """Maintain a strict sign change even if the midpoint is unresolved."""
    def sign(t):
        value = wave_sum(t/2, samples)
        return (value > (B >> 285)) - (value < -(B >> 285))
    out = []
    for left, right in brackets:
        if right > cap:
            break
        left_sign = sign(left)
        assert left_sign and sign(right) == -left_sign
        while right-left > Q(1, 32768):
            mid = (left+right)/2
            middle = sign(mid)
            if not middle:
                break
            if middle == left_sign:
                left = mid
            else:
                right = mid
        out.append((left, right))
    return out


def correlation(low, high, step, brackets, extra_bad_length):
    """Integrate a reference sign function and debit every possible sign mismatch."""
    centers = [(a+b)/2 for a, b in brackets]
    cuts = {Q(0), high-step}
    for x in [low-step, *centers, *(c-step for c in centers)]:
        if 0 < x < high-step:
            cuts.add(x)
    sites = sorted(cuts)
    lower = upper = Q(0)
    def weight(x):
        return ln(Q(high)/max(x, low))
    def primitive(x):
        # The two antiderivatives meet at low.
        debit = max(x-low, Q(0))
        return tuple(2*(x*y+debit) for y in weight(x))
    for a, b in zip(sites, sites[1:]):
        mid = (a+b)/2
        if (bisect_right(centers, mid+step)-bisect_right(centers, mid))%2:
            # The clipped log weight is constant on the prefix and convex above
            # the split. Midpoint and trapezoid bound each integral from below and above.
            left, right = primitive(a+step), primitive(b+step)
            integral_lo, integral_hi = right[0]-left[1], right[1]-left[0]
            midpoint_lo = 2*(b-a)*weight(mid+step)[0]
            trapezoid_hi = (b-a)*(weight(a+step)[1]+weight(b+step)[1])
            assert max(integral_lo, midpoint_lo) <= min(integral_hi, trapezoid_hi)
            lower += max(integral_lo, midpoint_lo)
            upper += min(integral_hi, trapezoid_hi)
    error = 2*weight(Q(0))[1]*(sum(b-a for a, b in brackets)+2*extra_bad_length)
    lower = max(0, (lower-error)/step)
    upper = min(2*(high-low)/step, (upper+error)/step)
    assert 0 <= lower <= upper
    return lower, upper


def smoothing_bits(q, low, high, step, allowance):
    """A priori regularization for the waveform normalized by its central value."""
    w = 2*ln(Q(high, low))[1]
    pole = 8*high**2 if q == 1 else 1
    bound = 8*factorial(2*high)*ceil(Q(q, 3))**(2*high+1)*pole
    bits = bound.bit_length()
    roots = 3*bits
    d = max(0, -floor_log2(allowance*step/(8*roots*w*high)))
    extra = max(0, (-floor_log2(allowance*step/(3*high*w))+1)//2)
    bad = 4*roots*high*Q(1, 2**d)
    good = 3*high*Q(1, 2*4**extra)
    assert (bad+good)*w <= allowance*step
    return 2*bits + roots*(d+2) + extra


def main():
    guardrails()
    rows, signs, triangles = {}, {}, {}
    moment_input = Path(__file__).with_name("disk_moments48.json").read_bytes()
    moments = json.loads(moment_input)
    for q, grid in theta_grid().items():
        tag = NAMES[q]
        samples = [0]*(2*len(grid)-1)
        samples[::2] = grid
        cuts = {0, *(low for low, _ in WINDOWS)}
        brackets, nodes, _ = physical_brackets(samples, 8, 220, cuts)
        rows[tag] = [window(q, low, high, brackets, nodes) for low, high in WINDOWS]
        census = max((r for r in rows[tag] if r["missing_inner_units_after_parity"] == 0),
                     key=lambda r: r["T"])
        assert census["H"] == 220
        count = sum(right <= 220 for _, right in brackets)
        triangles[tag] = triangle_budget(tag, moments[tag], [220, count, None, None, None, census["T"]])
        mesh_brackets, mesh_nodes, mesh_gaps = physical_brackets(samples, 32, 192, {0, 96, 192})
        fine = refine(mesh_brackets, samples, 192)
        signs[tag] = []
        for low, high in ((48, 96), (96, 192)):
            roots = [(a, b) for a, b in fine if b <= high]
            assert not any(a < high < b for a, b in fine)
            assert mesh_nodes[0] and mesh_nodes[high]
            assert mesh_nodes[0]*mesh_nodes[high] == (-1)**len(roots)
            # Independent of all real credits and of the earlier prefix census.
            # Every zero already inside high spends a full unit on [high, high+8].
            end = high+8
            total_outer = (main_increment_upper(q, high, end)+best_error(q, high, False, True)[0]
                           +best_error(q, end, True, True)[0])
            cap = floor(total_outer/(2*ln(Q(end, high))[0]))
            assert cap >= len(roots)
            possible_bad_cells = (cap-len(roots))//2
            target = (main_increment_upper(q, low, high) + best_error(q, low, False, True)[0]
                      + best_error(q, high, True, True)[0] - 4*ln(Q(high, low))[0])
            for step in (Q(1, 8), Q(1, 2), Q(1), Q(2), Q(4)):
                lower, upper = correlation(low, high, step, roots, possible_bad_cells*mesh_gaps[high])
                loss = Q(1, 16)
                signs[tag].append(dict(T=low, H=high, shift=str(step),
                                       strict_brackets=len(roots), all_zero_cap=cap,
                                       largest_sign_cell=str(mesh_gaps[high]),
                                       credit_interval=[floor(lower*MICRO), ceil(upper*MICRO)],
                                       smooth_epsilon_exponent=smoothing_bits(q, low, high, step, loss),
                                       smooth_margin_lower=floor((lower-loss-target)*MICRO),
                                       margin_over_test=[floor((lower-target)*MICRO),
                                                         ceil((upper-target)*MICRO)]))
    print(json.dumps(dict(units="outward millionths of log mass", mesh="1/8",
                          raw_sign_error="2^-285", rows=rows, sliding_signs=signs,
                          triangles=triangles, moments_sha256=sha256(moment_input).hexdigest()),
                     sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
