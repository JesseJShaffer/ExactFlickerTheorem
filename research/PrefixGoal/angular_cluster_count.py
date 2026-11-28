"""Count reflected-theta zeros in bisected disks, including multiplicity, without real-axis signs."""
import json
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import ceil, comb, factorial, isqrt, lcm
from pathlib import Path

from signed_lobe_margins import arithmetic_tail
from signed_lobe_packet import source_profiles
from uniform_jensen_disks import boundary, convolve, disk_count

HERE = Path(__file__).resolve().parent
SCALE = 1 << 240


def normalize(row, error):
    """Divide by a common power of two and debit all coefficient rounding."""
    norm = sum(map(abs, row))
    divisor = 1 << max(0, norm.bit_length() - 220)
    result = [round(Q(a, divisor)) for a in row]
    debit = ceil(Q(error + sum(abs(a - b*divisor) for a, b in zip(row, result)), divisor))
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return result, debit


def counted(row, error):
    """Strict Pellet counts after certified Graeffe steps, then an exact circle fallback."""
    original, original_error = normalize(row, error)
    row, error = original, original_error
    for step in range(7):
        norm = sum(map(abs, row))
        index = max(range(len(row)), key=lambda i: abs(row[i]))
        if 2*abs(row[index]) > norm + error:
            return index, step
        if error >= norm:
            break
        even = convolve(row[::2], row[::2])
        odd = convolve(row[1::2], row[1::2]) if len(row) > 1 else []
        graeffe = [0]*len(row)
        for i, value in enumerate(even):
            graeffe[i] = value
        for i, value in enumerate(odd, 1):
            graeffe[i] -= value
        row, error = normalize(graeffe, error*(2*norm + error))
    if any(abs(sum(a*s**i for i, a in enumerate(original))) <= original_error for s in (-1, 1)):
        return None, None
    try:
        boundary([[Q(a)] for a in original], Q(original_error))
        return disk_count([Q(a) for a in original]), 'Schur'
    except ValueError:
        return None, None


class Packet:
    def __init__(self, tag, data, scale, limit):
        self.limit = Q(limit)
        self.degree = len(data)-1
        weights = [factorial(self.degree)//factorial(k) for k in range(len(data))]
        self.mid = [(a+b)*w for (a, b, _), w in zip(data, weights)]
        self.err = [(b-a+2*e)*w for (a, b, e), w in zip(data, weights)]
        self.den = 2*scale*factorial(self.degree)
        full = [(Q(a-e, scale*factorial(k)), Q(b+e, scale*factorial(k)))
                for k, (a, b, e) in enumerate(data)]
        self.tail, self.anchor = arithmetic_tail(tag, self.limit, full)

    @lru_cache(None)
    def disk(self, left, right, frequency=False):
        center, radius = (left+right)/2, (right-left)/2
        outer = max(abs(left), abs(right))
        source = self.mid
        if frequency:
            outer = outer**2
            source = [0]*(2*self.degree+1)
            source[::2] = [a*(-1)**k for k,a in enumerate(self.mid)]
        assert radius > 0 and outer <= self.limit
        den = lcm(center.denominator, radius.denominator)
        a, b = int(center*den), int(radius*den)
        n = len(source)-1
        shift = [a**j for j in range(n+1)]
        stretch = [b**j for j in range(n+1)]
        aligned = [source[j]*den**(n-j) for j in range(n+1)]
        coeffs = [stretch[k]*sum(aligned[j]*comb(j,k)*shift[j-k]
                                  for j in range(k,n+1) if aligned[j])
                  for k in range(n+1)]
        scale = self.den*den**n
        row = [round(Q(v*SCALE, scale)) for v in coeffs]
        roundoff = Q(sum(abs(a*SCALE-b*scale) for a,b in zip(coeffs,row)), scale)
        head = 0
        for v in reversed(self.err):
            head = head*outer + v
        error = ceil(roundoff+SCALE*(head/self.den+self.tail*(outer/self.limit)**(self.degree+1)))
        return row, error

    @lru_cache(None)
    def count(self, left, right, square=False, lift=0, frequency=False):
        row, error = self.disk(left, right, frequency)
        if square:
            error *= 2*sum(map(abs, row))+error
            row = convolve(row, row)
            row[0] += lift*SCALE**2
            assert row[0].denominator == 1
            row[0] = int(row[0])
        return counted(row, error)


def split_count(model, left, right, n, square=False, lift=0):
    for ratio in (Q(1,2), Q(3,8), Q(5,8), Q(7,16), Q(9,16)):
        cut = left+(right-left)*ratio
        hits = []
        for a,b in [(left,cut),(cut,right)]:
            m, _ = model.count(a,b,square,lift)
            if m is not None:
                assert m <= n
                if m == n:
                    return [(a,b,n)], None
                hits.append((a,b,m))
        if len(hits)==2:
            loss = n-sum(m for _,_,m in hits)
            assert loss >= 0 and loss%2==0
            witness = [str(cut),hits[0][2],hits[1][2],loss] if loss else None
            return [row for row in hits if row[2]], witness
    raise ArithmeticError(('unresolved split',left,right,n,square,lift))


def subdivide(model, left, right, depth, square=False, lift=0):
    n, mode = model.count(left, right, square, lift)
    if n is None or n <= 0:
        raise ArithmeticError(('parent count',left,right,n,square,lift))
    leaves = [(left,right,n)]
    losses = []
    for level in range(1,depth+1):
        new = []
        for a,b,m in leaves:
            keep, witness = split_count(model,a,b,m,square,lift)
            if witness is not None:
                losses.append([level,str(a),str(b),*witness])
            new.extend(keep)
        leaves = new
    assert sum(m for _,_,m in leaves) + sum(item[-1] for item in losses) == n
    return n, mode, leaves, losses


def frequency_mesh(model, height):
    """Three independently counted disks per center, in the physical frequency variable."""
    bins = [0, 0, 0]
    methods = set()
    step = Q(1,8)
    for j in range(8*height+1):
        center = j*step
        counts = []
        for left,right in ((center-1,center+1),(center-1,center),(center,center+1)):
            count, method = model.count(left,right,frequency=True)
            if count is None:
                raise ArithmeticError(('unit frequency contour', center, left, right))
            methods.add(str(method))
            counts.append(count)
        parent, left, right = counts
        assert parent==left+right
        if parent>=len(bins):
            bins.extend([0]*(parent+1-len(bins)))
        bins[parent]+=1
    h = step/2
    return dict(height=height, centers=sum(bins), parent_count_histogram=bins,
                methods=sorted(methods), transverse_squared_upper=str(h*(1-h)))


def continuous_centers(model):
    """Map the complete unit frequency disk to the tested square parent or the origin disk."""
    assert model.count(Q(-2), Q(2))[0] == 0
    def inside_parent(x_squared):
        return (x_squared + Q(1,4))**2 < model.limit*(x_squared - Q(1,4))
    assert inside_parent(1)
    height = 0
    while inside_parent((height+2)**2):
        height += 1
    # Convexity in x² puts the maximum of this quadratic at an endpoint.
    assert inside_parent((height+1)**2) and not inside_parent((height+2)**2)
    return height


def geometry_controls():
    """Integrate the integer defect exactly over the chambers of a known parent."""
    a, b = Q(-2), Q(2)
    roots = [(Q(-1,2), Q(0), 2), (Q(0), Q(1,3), 1), (Q(0), Q(-1,3), 1),
             (Q(1), Q(1,4), 2), (Q(1), Q(-1,4), 2)]
    cuts = {a,b}
    total_width = Q(0)
    for x,y,m in roots:
        start, end = x-y*y/(b-x), x+y*y/(x-a)
        assert a < start <= end < b
        cuts.update((start,end))
        total_width += m*y*y*(b-a)/((x-a)*(b-x))

    coefficients = [Q(1)]
    for factor in ((Q(1,2),1), (Q(1,2),1), (Q(1,9),0,1),
                   (Q(17,16),-2,1), (Q(17,16),-2,1)):
        coefficients = convolve(coefficients,factor)
    def schur(left,right):
        center, radius = (left+right)/2, (right-left)/2
        coeff = [radius**k*sum(coefficients[j]*comb(j,k)*center**(j-k)
                                for j in range(k,len(coefficients))) for k in range(len(coefficients))]
        return disk_count(coeff)
    parent = schur(a,b)
    swept = 0
    cuts = sorted(cuts)
    for lo, hi in zip(cuts,cuts[1:]):
        c = (lo+hi)/2
        deficit = parent-schur(a,c)-schur(c,b)
        assert deficit == sum(m for x,y,m in roots if (x-a)*(c-x)<y*y and (x-c)*(b-x)<y*y)
        swept += (hi-lo)*deficit
    assert swept == total_width

    # The conjugate pair at Re=1/16 evades every 1/8-grid chart for a sharp range of y².
    h = Q(1,16)
    below, above = h*(1-h)-Q(1,2**20), h*(1-h)+Q(1,2**20)
    losses = []
    for y_squared in (below,above):
        losses.append(sum(2 for j in range(-9,10)
                          if abs(h-2*h*j) < (h-2*h*j)**2+y_squared < 1))
    assert losses[0] == 0 < losses[1] and below > 0
    return dict(chambers=len(cuts)-1, root_multiplicity=parent, integrated_loss=str(swept),
                threshold=str(h*(1-h)), threshold_test_offset='1/1048576', grid_losses=losses)


def chart_schedule(height, cell_width):
    """Integer sufficient budgets for three boundary-clear contours somewhere in the cell."""
    assert 0 < cell_width <= 1
    orders = 1028 + 2*ceil(abs(height))
    centers = 16*(orders+1)
    clearance = (cell_width/(48*(orders+1)))**2
    ratio = 8/clearance
    assert ratio.denominator == 1
    bits = (int(ratio)-1).bit_length()
    assert 2**(bits-1) < ratio <= 2**bits
    lower_margin_bits = (2+bits)*orders
    degree = lower_margin_bits + orders + 4
    max_bad_centers = 6*orders + centers//4
    assert max_bad_centers < centers and 12*orders*cell_width/(48*(orders+1)) <= cell_width/4
    raw_bits = lower_margin_bits + 3 + 2*ceil(abs(height))
    joins = {}
    for p in (1,3):
        const = 4*max(1,Q(p,2))*(Q(16,p)+Q(16,p)**2/6)
        m = raw_bits + ceil(const).bit_length() + 3
        length = ceil(Q(2*m*m,3*p))-1
        assert 3*p*(length+1) >= 2*m*m and const < 2**(m-raw_bits-2)
        joins[str(p)] = length
    source_caps = {}
    for q in (1,4,12):
        const = Q(320*q,3)*(Q(4*q,3)**2/2+4)
        m = raw_bits + ceil(const).bit_length() + 3
        square = ceil(Q(4*q*m,3))
        cap = 1+isqrt(square-1)
        assert 3*cap**2 >= 4*q*m and const < 2**(m-raw_bits-2)
        source_caps[str(q)] = cap
    return dict(height=height,cell_width=str(cell_width),orders_upper=orders,
                center_count=centers,max_bad_centers=max_bad_centers,
                clearance=str(clearance),normalized_lower_modulus_bits=lower_margin_bits,
                sufficient_local_taylor_degree=degree,raw_lower_modulus_bits=raw_bits,
                eta_join_from=joins,physical_source_through=source_caps)


def eta_returns(tag, moments, scale, eta):
    """Prove conservation on the very charts losing a pair at the early geometric joins."""
    p = 1 if tag == 'chi12' else 3
    rows = []
    for case in eta['rows']:
        if case['p'] != p:
            continue
        x,y = [Q(v,eta['root_centers_decimal_scale']) for v in case['frequency_center_scaled']]
        radius_error = Q(1,case['radius_den'])
        center = Q(round(64*x),64)
        radius = ceil(y+radius_error)
        distance = abs(x-center)+radius_error
        assert case['zero_count'] == 1 and y > radius_error
        assert distance**2+(y+radius_error)**2 < radius**2
        assert radius*distance < (y-radius_error)**2
        rows.append((case['K'],center,radius))
    model = Packet(tag,moments,scale,max((abs(c)+r)**2 for _,c,r in rows))
    result = []
    for early, center, radius in rows:
        disks = [(center-radius,center+radius),(center-radius,center),(center,center+radius)]
        inputs = [model.disk(left,right,frequency=True) for left,right in disks]
        for bits in range(4,201,4):
            lower = SCALE >> bits
            counts = [counted(row, error+lower)[0] for row,error in inputs]
            if None not in counts:
                break
        else:
            raise ArithmeticError(('uncertified eta return',tag,early))
        assert counts[0]==counts[1]+counts[2]
        L = max(1,ceil(Q(radius,2)))
        const = 4*max(1,Q(p,2))*(factorial(L-1)*Q(16,p)**L+Q(factorial(L),6)*Q(16,p)**(L+1))
        m = bits+ceil(const).bit_length()+1
        join = ceil(Q(2*m*m,3*p))-1
        assert const < 2**(m-bits) and 3*p*(join+1) >= 2*m*m
        result.append(dict(early_join=early,center=str(center),radius=radius,early_loss_at_least=2,
                           limit_and_late_counts=counts,raw_modulus_lower_bits=bits,all_joins_from=join))
    return result


def main():
    if not __debug__:
        raise ValueError('Run with assertions enabled')
    raw = (HERE/'signed_lobe_packet.json').read_bytes()
    data = json.loads(raw)
    assert data['addresses']==source_profiles()
    eta_raw = (HERE/'eta_geometric_zeros.json').read_bytes()
    eta = json.loads(eta_raw)
    report = {}
    for tag, limit, height in [('xi',1024,28),('chi4',512,20),('chi12',384,16)]:
        model = Packet(tag,data['moments'][tag],data['scale'],limit)
        n, mode, leaves, lost = subdivide(model,-Q(limit),Q(0),14)
        assert not lost
        assert len(leaves)==n and all(m==1 for _,_,m in leaves)
        apertures = [((b-a)/2)/min(abs(a),abs(b)) for a,b,_ in leaves]
        # Apply the same circuit to a true double zero of the squared physical function.
        # Use the dyadic cell containing the rightmost certified zero as the parent.
        p = next(i for i in range(1,limit//8+2) if -8*i <= (leaves[-1][0]+leaves[-1][1])/2)
        a,b = Q(-8*p),Q(-8*p+8)
        assert model.count(a,b)[0]==1
        n2, _, double, dlost = subdivide(model,a,b,12,True)
        assert n2==2 and not dlost and len(double)==1 and double[0][2]==2
        # Choose a reproducible positive vertical lift tying its size to the local boundary.
        # Only a strict count at the original parent and a subsequent strict deficit are credited.
        for power in range(16,121,4):
            lift = Q(1,2**power)
            if model.count(a,b,True,lift)[0]!=2:
                continue
            _, _, survivors, missing = subdivide(model,a,b,20,True,lift)
            if missing and not survivors:
                break
        else:
            raise ArithmeticError('lifted pair not isolated')
        report[tag] = dict(parent=[-limit,0,n,mode],positive_axis_anchor=model.anchor,depth=14,
            frequency_mesh=frequency_mesh(model,height), continuous_center_height=continuous_centers(model),
            aperture_upper=str(max(apertures)),leaves=[[str(a),str(b),m] for a,b,m in leaves],
            double_parent=[str(a),str(b)],double_leaf=[str(v) for v in double[0]],
            added_positive_power_of_two=-power,lifted_loss=missing)
        if tag != 'xi':
            report[tag]['eta_returns'] = eta_returns(tag,data['moments'][tag],data['scale'],eta)
    schedules = [chart_schedule(t,h) for t,h in ((32,Q(1,8)),(256,Q(1,32)),(1024,Q(1,128)))]
    print(json.dumps(dict(input_sha256=sha256(raw).hexdigest(),eta_input_sha256=sha256(eta_raw).hexdigest(),
                          geometry=geometry_controls(),
                          sufficient_budgets=schedules,families=report),
                     sort_keys=True,separators=(',',':')))


if __name__=='__main__':
    main()
