"""Positive Jacobian mass from local physical Taylor coefficients, with outward debits."""
import json
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import ceil, factorial, floor, isqrt, lcm
from pathlib import Path

from angular_cluster_count import Packet, SCALE
from annular_lower_bound import PI_HI, PI_LO, best_error, conductor_log, ln, main_increment_upper
from signed_lobe_packet import B, expint, source_profiles
from zero_product_margins import floor_log2

HERE = Path(__file__).resolve().parent
MILLION = 10**6


@lru_cache(None)
def density_lower(v):
    """Lower bound for exp(-v/(1-v))/(1-v)^2, the normalized radial density."""
    if v >= Q(15, 16):
        return Q(0)
    x = -v/(1-v)
    lo = expint(floor(B*x), ceil(B*x))[0]
    return Q(lo, B)/(1-v)**2


def transport_bits(q, H, d):
    """For normalized Y, every image in this dyadic disk admits d-transport."""
    A = H+2
    n = ceil(A)
    pole = 8*n*n if q == 1 else 1
    L = (8*factorial(2*n)*ceil(Q(q, 3))**(2*n+1)*pole).bit_length()
    K = 3*L
    exponent = 2*L + K*(-floor_log2(d/(16*A*(K+1)))) + 2
    return dict(height=H, displacement=str(d), zero_cap=K, image_bits=exponent)


def center_proposal(packet, a, b):
    """The old square cell suggests a center for three linear corrections."""
    x = -(Q(a)+Q(b))/2
    center = Q(isqrt(floor(x*2**64)), 2**32)
    for size in (Q(1, 16), Q(1, 32), Q(1, 64)):
        row, _ = packet.disk(center-size, center+size, frequency=True)
        center = Q(round((center-size*Q(row[0], row[1]))*2**72), 2**72)
    return center


def chart_data(packet, center, radius):
    row, error = packet.disk(center-radius, center+radius, frequency=True)
    first = abs(row[1])
    nonlinear = sum(Q(abs(v), 2**j) for j, v in enumerate(row) if j >= 2)
    derivative = sum(Q(j*abs(v), 2**(j-1)) for j, v in enumerate(row) if j >= 2)
    boundary = 2*first-sum(map(abs, row))-error
    return dict(first=first, offset=abs(row[0]), value_err=nonlinear+error,
                derivative_err=derivative+2*error, boundary=boundary)


def direct_mass(c, image, power):
    """Integrate a pointwise lower bound over rings of the *affine* physical chart."""
    first = c["first"]
    assert 2*(c["offset"]+image) <= first and c["boundary"] > image
    delta = c["value_err"]/image
    slope = 1-c["derivative_err"]/first
    assert 0 < slope <= 1 and 0 <= delta < 1
    # Round the two error bounds outward before summing to limit denominator growth.
    delta = Q(ceil(delta*2**24), 2**24)
    slope = Q(floor(slope*2**24), 2**24)
    total = Q(0)
    for j in range(256):
        lo, hi = Q(j, 256), Q(j+1, 256)
        left, right = max(0, lo-delta), hi+delta
        if right >= 1:
            continue
        density = min(density_lower(left**(2*power)), density_lower(right**(2*power)))
        # Downward rounding of the summand leaves an exact rational lower bound.
        gain = (hi*hi-lo*lo)*left**(2*power-2)*density
        total += Q(floor(gain*2**56), 2**56)
    mass = power**2*slope**2*total
    assert 0 < mass < power
    return floor(mass*MILLION)


def family_chart(tag, q, moments, scale, previous):
    limit = -previous["parent"][0]
    packet = Packet(tag, moments, scale, limit)
    centers = [center_proposal(packet, a, b) for a, b, _ in previous["leaves"]]
    assert len(set(centers)) == len(centers)
    nominal = Q(1, 512)
    slopes = [chart_data(packet, c, nominal)["first"] for c in centers]
    # A single raw image radius works on every disjoint chart of this family.
    bits = -floor_log2(Q(min(slopes), 6*SCALE))
    image = SCALE*Q(2)**(-bits)
    charts = []
    intervals = []
    first_control = None
    for center, slope in sorted(zip(centers, slopes)):
        radius = nominal*Q(2)**(-floor_log2(Q(slope, 6*image)))
        c = chart_data(packet, center, radius)
        mass = direct_mass(c, image, 1)
        double = direct_mass(c, image, 2)
        intervals.append((center-radius, center+radius))
        charts.append(dict(center=str(center), radius=str(radius),
                           mass_lower=mass, squared_mass_lower=double))
        if first_control is None:
            # Y^2 + c0 has no preimages of |a|<image^2 on the inner disk,
            # while both orders remain detectable in a larger disk.
            row, err = packet.disk(center-radius, center+radius, True)
            upper = sum(map(abs, row))+err
            offset = Q(2)**(floor_log2(Q(upper*upper, SCALE**2))+2)
            outer = chart_data(packet, center, Q(1, 4))["boundary"]
            assert outer > 0 and upper**2+image**2 < offset*SCALE**2 < outer**2-image**2
            first_control = dict(offset=str(offset), inner_mass=0, outer_mass=2)
    assert all(b < c for (_, b), (c, _) in zip(intervals, intervals[1:]))
    T, H = 8, min(isqrt(limit)-1, ceil(max(b for _, b in intervals)))
    total = main_increment_upper(q, T, H)+best_error(q, T, False, True)[0]+best_error(q, H, True, True)[0]
    real_credit = Q(0)
    for chart, (_, right) in zip(charts, intervals):
        if right < H:
            # Each full chart has mass at least this direct lower bound. Every
            # contributing preimage and its matched true zero are inside the disk.
            real_credit += 2*ln(Q(H)/max(T, right))[0]*Q(chart["mass_lower"], MILLION)
    threshold = 4*ln(Q(H,T))[0]
    return dict(image_radius_bits=bits, charts=charts, lifted_square=first_control,
                window=[T,H], credit_lower=floor(real_credit*MILLION),
                delta_upper=ceil(total*MILLION),
                exclusion_margin_lower=floor((threshold-total+real_credit)*MILLION))


def equal_radius_control():
    """Two monic even quartics of central value one with identical radial mass."""
    x, y = Q(12, 13), Q(5, 13)
    modulus_squared = x*x+y*y
    # ((t-x)^2+y^2)((t+x)^2+y^2) has four nonreal unit roots.
    middle = 2*modulus_squared-4*x*x
    assert modulus_squared == 1 and middle == -Q(238, 169) and 0 < y < Q(1, 2)
    assert (x*x-y*y)**2+(2*x*y)**2 == 1
    return dict(radii_squared=[1]*4, real_middle=-2, nonreal_middle=str(middle),
                nonreal_height=str(y), off_axis_orders=[0, 4])


def certified_collar(q, annuli):
    """Transfer a complete inner census to the full-width and thin positive integrals."""
    census = max((row for row in annuli if row["missing_inner_units_after_parity"] == 0
                  and row["both_endpoint_signs_strict"] and row["pair_margin_lower"] > 0),
                 key=lambda row: row["T"])
    H = census["T"]
    assert H % 2 == 0
    T = H//2
    d = Q(1, (H.bit_length()+1)**2)
    count = 2*census["prefix"]
    loss = 4*d*count/T
    ratio = ln(Q(H, T))
    base = (H-T)*(conductor_log(q, T)[0]-2) + H*ratio[0]
    phase = Q(3 if q == 4 else 1, 4) - Q(1, 2) + 2*int(q == 1)
    lower_main = min(base/PI_LO, base/PI_HI) + min(phase*x for x in ratio)
    lower = 2*(lower_main-best_error(q, H, False, True)[0]-best_error(q, T, True, True)[0])-loss
    assert lower > 0 and loss < 8*ratio[0]
    return dict(window=[T,H], half_width=str(d), frequency_order=count, collar_mass=0,
                radial_loss_upper=ceil(loss*MILLION), area_lower=floor(lower*MILLION))


def direct_collar(packet, height, half_width, bits=64):
    """Prove a minimum modulus on a closed physical rectangle without any root census."""
    top = Q(1, 2)+half_width
    threshold = Q(SCALE, 2**bits)
    smallest, leaves, max_depth = None, 0, 0
    covered = Q(0)
    for column in range(2*height):
        center = Q(2*column+1, 4)
        row, error = packet.disk(center-1, center+1, frequency=True)
        # The Taylor enclosure already debits every rounded-away coefficient.
        row = row[:1+max(j for j,v in enumerate(row) if v)]
        derivative = sum(j*abs(v) for j, v in enumerate(row))
        assert Q(1, 4)+top < 1
        boxes = [(Q(-1, 4), Q(1, 4), half_width, top, 0)]
        while boxes:
            left, right, bottom, high, level = boxes.pop()
            x, y = (left+right)/2, (bottom+high)/2
            den = lcm(x.denominator, y.denominator)
            a, b = int(den*x), int(den*y)
            re, im, scale = row[-1], 0, 1
            for v in reversed(row[:-1]):
                scale *= den
                re, im = scale*v+a*re-b*im, b*re+a*im
            width, depth = right-left, high-bottom
            lower = Q(max(abs(re), abs(im)),scale)-error-derivative*(width+depth)/2
            if lower > threshold:
                floor_lower = floor(lower)
                smallest = floor_lower if smallest is None else min(smallest, floor_lower)
                covered += width*depth
                leaves += 1
                max_depth = max(max_depth, level)
            elif level >= 32:
                raise ArithmeticError(("physical collar unresolved", column, x, y))
            elif width >= depth:
                boxes.extend([(left,x,bottom,high,level+1),(x,right,bottom,high,level+1)])
            else:
                boxes.extend([(left,right,bottom,y,level+1),(left,right,y,high,level+1)])
    assert smallest > threshold and covered == height*(top-half_width)
    return dict(height=height, half_width=str(half_width), top=str(top), rectangle_leaves=leaves,
                max_depth=max_depth, raw_modulus_lower=str(Q(smallest,SCALE)), image_bits=bits)


def displacement_budget(q, U):
    """Explicit dyadic first-moment cap for the four reflected copies."""
    X = 32*q*U
    mean = 12*(1+128*q)*(1+ln(Q(X))[1])+Q(2*(66*q)**2, X)
    green = ln(Q(2))[1]+ln(1+mean)[1]/2
    return dict(U=U, source_cutoff=X, mean_square_upper=ceil(mean),
                displacement_sum_upper=ceil(30*(U+1)*green))


def main():
    if not __debug__:
        raise ValueError("Assertions must be enabled")
    raw = (HERE/"signed_lobe_packet.json").read_bytes()
    prior = (HERE/"angular_cluster_count.json").read_bytes()
    annular = (HERE/"annular_lower_bound.json").read_bytes()
    source = json.loads(raw)
    assert source["addresses"] == source_profiles()
    previous = json.loads(prior)["families"]
    annuli = json.loads(annular)["rows"]
    family, transported, collars, direct = {}, {}, {}, {}
    for tag, q in (("xi",1), ("chi4",4), ("chi12",12)):
        family[tag] = family_chart(tag, q, source["moments"][tag], source["scale"], previous[tag])
        packet = Packet(tag, source["moments"][tag], source["scale"], -previous[tag]["parent"][0])
        height = family[tag]["window"][1]
        direct[tag] = [direct_collar(packet, height, Q(1,den)) for den in (64,4096)]
        collars[tag] = certified_collar(q, annuli[tag])
        transported[tag] = []
        for row in annuli[tag]:
            T, H = row["T"], row["H"]
            # This schedule uses only H; for H=2^j it gives d=1/(j+2)^2.
            d = Q(1, (H.bit_length()+1)**2)
            count = row["prefix"]+row["later_brackets"]
            loss = 8*d*count/T
            full_margin = 2*Q(row["pair_margin_lower"],MILLION)-loss
            transported[tag].append([T,H,str(d),floor(full_margin*MILLION)])
    examples = {str(q):[transport_bits(q, 2**j, Q(1,(j+2)**2)) for j in (6,10,14)]
                for q in (1,4,12)}
    first_moment = {str(q):[displacement_budget(q,U) for U in (16,256,65536)]
                    for q in (1,4,12)}
    print(json.dumps(dict(units="outward millionths", families=family, full_margins=transported,
                          equal_radius_control=equal_radius_control(), certified_collars=collars,
                          direct_collars=direct, first_moment_integer_caps=first_moment,
                          analytic_budgets=examples, inputs_sha256=[sha256(x).hexdigest()
                          for x in (raw, prior, annular)]), sort_keys=True, separators=(",",":")))


if __name__ == "__main__":
    main()
