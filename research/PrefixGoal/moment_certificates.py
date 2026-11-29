"""Enclose the three actual moment towers and certify the first four open row-zero degrees."""
from fractions import Fraction as F
import argparse
import json
import math
from pathlib import Path

from mpmath import iv
from sympy import Poly, Rational, symbols

ORDER = 64
PANELS = 256
LAST_SOURCE = 80
MAX_MOMENT = 16
SCALE = 2**260


def interpolatory_weights(order):
    """Integrals of the Lagrange basis on the equally spaced nodes of [0,1]."""
    degree = order - 1
    coeff = [1]
    for j in range(order):
        coeff = [a - j*b for a, b in zip([0]+coeff, coeff+[0])]
    weights = []
    for j in range(order):
        q = [1]
        for a in reversed(coeff[1:-1]):
            q.append(a + j*q[-1])
        integral = sum(F(a * degree**k, k+1) for k, a in enumerate(reversed(q)))
        denom = (-1)**(degree-j) * math.factorial(j) * math.factorial(degree-j)
        weights.append(integral / denom)
    for k in range(order):
        if sum(w*F(j,degree)**k for j,w in enumerate(weights)) != F(1,k+1):
            raise ValueError(f"Quadrature weights failed their degree-{k} moment identity")
    return weights


def interval(q):
    return iv.mpf(q.numerator)/q.denominator


def finite_kernels(u):
    """z=π exp(2u)/12. One Gaussian q covers the three discriminants."""
    z = iv.pi*iv.exp(2*u)/12
    base = iv.exp(-z)
    half = iv.exp(u/2)
    sums = [iv.mpf(0) for _ in range(3)]
    for m in range(1,LAST_SOURCE+1):
        sq = m*m
        # On the real integration path, real terms with z*m² >= 512
        # (including every larger m) fit the rounding budget documented in README.
        if z.a*sq >= 512:
            break
        term = base**sq
        x = 12*z*sq
        sums[0] += (4*x*x-6*x)*term**12
        if m%2:
            sums[1] += (1 if m%4==1 else -1)*m*term**3
            if m%3:
                sums[2] += (1 if m%12 in (1,11) else -1)*term
    return 2*half*sums[0],4*half**3*sums[1],4*half*sums[2]


def coefficients(max_moment=MAX_MOMENT, panels=PANELS, scale=SCALE, source_bits=240):
    # At u >= 4, 96*log(u) <= 34*u and exp(2*u)/8 >= 40*u+190.
    if not 0 <= max_moment <= 48 or panels <= 16 or scale < 1 or not 1 <= source_bits <= 480:
        raise ValueError("Invalid moment order, panel count, coefficient scale or source budget")
    iv.prec = 350
    ws = interpolatory_weights(ORDER)
    amplitude = sum(map(abs,ws))
    radius_ratio = F(16, panels)
    moments = [[iv.mpf(0) for _ in range(max_moment+1)] for _ in range(3)]
    for t in range(panels*(ORDER-1)+1):
        j = t%(ORDER-1)
        w = ws[j] if j else ws[0] * (1 if t in (0,panels*(ORDER-1)) else 2)
        u = interval(F(4*t,panels*(ORDER-1)))
        kers = finite_kernels(u)
        weight = interval(4*w/panels)
        u2 = u*u
        for k in range(max_moment+1):
            for acc, val in zip(moments,kers):
                acc[k] += weight*val
            weight *= u2
    out = {}
    for tag, seq in zip(('xi','chi4','chi12'),moments):
        bounds = []
        for k, value in enumerate(seq):
            # Taylor remainder on radius 1/8, with quadrature exact through order 63.
            quad = 4*2**30*5**(2*k)*radius_ratio**ORDER*(1+amplitude)/(1-radius_ratio)
            error = quad + F(1,2**200) + F(4*4**(2*k),2**source_bits)*(1+amplitude)
            err = interval(error)
            factor = interval(F(math.factorial(k),math.factorial(2*k)))
            a = factor*(value-err)*scale
            b = factor*(value+err)*scale
            bounds.append([int(a.a)-1, int(b.b)+1])
        if any(a <= 0 or a > b for a,b in bounds):
            raise ValueError(f"Unable to certify a positive moment enclosure for {tag}")
        out[tag] = bounds
    return out


def ratio(q):
    return [int(q.numerator), int(q.denominator)]

def lean_tables(boxes, rows):
    """Re-express gamma enclosures as outward raw moment bands at the project's P36 scale."""
    lines = ["def Family.rawBands : Family → List (ℕ × ℕ)"]
    for label, seq in sorted(boxes.items()):
        bands = []
        for k,(lo,hi) in enumerate(seq):
            fac = F(10**36*math.factorial(2*k), SCALE*math.factorial(k))
            bands.append(f"({math.floor(lo*fac)}, {math.ceil(hi*fac)})")
        lines.append(f"  | .{label} => ["+",\n      ".join(bands)+"]")
    lines.extend(["","def Family.testNodes : Family → ℕ → List (ℕ × ℕ)"])
    for label, group in sorted(rows.items()):
        for index, data in sorted(group.items(),key=lambda item:int(item[0])):
            pairs = ", ".join(f"({-p}, {q})" for p,q in data["nodes"])
            lines.append(f"  | .{label}, {index} => [{pairs}]")
    lines.append("  | _, _ => []")
    return "\n".join(lines)


def certify(boxes,d):
    # Only the exact interval signs below are used as the hyperbolicity witness.
    x = symbols('x')
    mid = Poly(sum(math.comb(d,k)*(a+b)*x**k for k,(a,b) in enumerate(boxes[:d+1])),x)
    roots = mid.intervals(eps=Rational(1,128))
    if len(roots)!=d or any(mult!=1 for _,mult in roots):
        raise ValueError(f'degree {d}: incomplete candidate separation')
    def rational(v):
        return F(int(v.p),int(v.q))
    left = [rational(ivl[0]) for ivl,_ in roots]
    right = [rational(ivl[1]) for ivl,_ in roots]
    nodes = [left[0]-1]+[(r+l)/2 for r,l in zip(right,left[1:])]+[right[-1]/2]
    margins = []
    lower_cuts = []
    upper_cuts = []
    for j,r in enumerate(nodes):
        # Multiply the signed sum by SCALE * denominator^d for integer checking.
        a,b = r.numerator,r.denominator
        vals = [(-1)**(d-j)*math.comb(d,k)*a**k*b**(d-k) for k in range(d+1)]
        margin = sum(min(v*l,v*h) for v,(l,h) in zip(vals,boxes))
        assert r < 0 and margin > 0 and (j==0 or nodes[j-1]<r)
        margins.append(margin)
        cuts = [-math.comb(d,k)*r**(k-d) for k in range(d)]
        if j%2 == 0:
            lower_cuts.append(sum(max(v*l,v*h) for v,(l,h) in zip(cuts,boxes)))
        else:
            upper_cuts.append(sum(min(v*l,v*h) for v,(l,h) in zip(cuts,boxes)))
    lower, upper = max(lower_cuts), min(upper_cuts)
    lo, hi = boxes[d]
    assert lower < lo <= hi < upper
    return dict(nodes=[ratio(x) for x in nodes],lower_numerators=margins,
                top_cut_interval_scaled=[ratio(lower),ratio(upper)],
                relative_reserve=ratio(min(lo-lower,upper-hi)/hi))


def main():
    if not __debug__:
        raise RuntimeError('Certificate checks require Python assertions. Run without -O.')
    arg = argparse.ArgumentParser()
    arg.add_argument('--check',action='store_true')
    opts = arg.parse_args()
    boxes = coefficients()
    rows = {name:{d:certify(box,d) for d in range(13,17)} for name,box in boxes.items()}
    data = dict(scale=SCALE,boxes=boxes,rows=rows,order=ORDER,panels=PANELS,last_source=LAST_SOURCE)
    encoded = json.dumps(data,sort_keys=True,indent=2)+'\n'
    target = Path(__file__).with_name('finite_prefix_nodes.json')
    lean = Path(__file__).with_name('FiniteRows.lean')
    before, body = lean.read_text().split('-- BEGIN generated rational data\n')
    _, after = body.split('\n-- END generated rational data')
    replacement = before+'-- BEGIN generated rational data\n'+lean_tables(boxes,rows)+'\n-- END generated rational data'+after
    if opts.check:
        assert target.read_text()==encoded and lean.read_text()==replacement
    else:
        target.write_text(encoded)
        lean.write_text(replacement)
    print('Replayed 12 rational sign certificates with external interval quadrature for the moment inputs.')


if __name__=='__main__':
    main()
