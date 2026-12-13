"""Check the receipt without importing the producer. All comparisons are rational."""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial, isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
U = 1 << 256
DEGREES = (2, 3, 5, 8, 12, 20, 32)


def determinant(y, diagonal, edge_sq):
    """Bareiss elimination on yI-J with edges 1 and e² by diagonal similarity."""
    d = len(diagonal)
    a = [[0]*d for _ in diagonal]
    for i, entry in enumerate(diagonal):
        a[i][i] = y-entry
        if i:
            a[i-1][i], a[i][i-1] = -1, -edge_sq[i-1]
    sign = prev = 1
    for i in range(d-1):
        if not a[i][i]:
            pivot = next((j for j in range(i+1,d) if a[j][i]), None)
            if pivot is None:
                return 0
            a[i], a[pivot] = a[pivot], a[i]
            sign = -sign
        for j in range(i+1,d):
            for k in range(i+1,d):
                v = a[j][k]*a[i][i] - a[i][k]*a[j][i]
                a[j][k], rem = divmod(v, prev)
                assert rem == 0
        prev = a[i][i]
    return sign*a[-1][-1]


def source(y, d, n, b):
    if n is None:
        h, f = 1, y
        for k in range(1,d):
            h, f = f, y*f-k*h
        return f
    # Direct evaluation at a+b-y/2 of genLaguerrePoly (a-1) d.
    a = n+Q(1,2)
    ans, rising = Q(0), Q(1)
    for j in range(d,-1,-1):
        ans = ans*(Q(y,2)-a-b)+rising/(factorial(j)*factorial(d-j))
        rising *= a+j-1
    return (factorial(d) << d)*ans


def horner(c, x):
    lo = hi = c[-1]
    for v in reversed(c[:-1]):
        products = [r*t for r in (lo,hi) for t in x]
        lo,hi = v+min(products),v+max(products)
    return lo,hi


def strict_sign(c, x):
    lo,hi = horner(c, x)
    assert hi < 0 or lo > 0
    return 1 if lo > 0 else -1


def box(pair):
    lo,hi = pair
    assert type(lo) is type(hi) is int and 0 <= hi-lo <= (1 << 56)
    return Q(lo,U),Q(hi,U)


def prove_model(model, d, n=None, b=0):
    c = model['coefficients']
    assert len(c) == d+1 and c[d] == 1 and model['error'] == '0/1'
    diag = [0 if n is None else 2*(b-2*i) for i in range(d)]
    edges = [j if n is None else 4*j*n+2*j*(2*j-1) for j in range(1,d)]
    for y in range(d+1):
        assert determinant(y,diag,edges) == source(y,d,n,b) == horner(c,(y,y))[0]
    roots = list(map(box,model['roots']))
    assert len(roots) == d
    for i,(lo,hi) in enumerate(roots):
        assert lo < hi and (not i or roots[i-1][1] < lo)
        assert strict_sign(c,(lo,lo))*strict_sign(c,(hi,hi)) == -1
    return roots


def radical(v):
    # Finer mesh than the receipt. v is positive and integral or half-integral.
    w = 1 << 384
    a = isqrt(int(v*w*w))
    assert a*a <= v*w*w < (a+1)*(a+1)
    return Q(a,w),Q(a+(a*a != v*w*w),w)


def gap(x,y):
    return max(0,x[0]-y[1],y[0]-x[1]),max(x[1]-y[0],y[1]-x[0])


def contains(field, interval):
    l,h = box(field)
    assert l <= interval[0] <= interval[1] <= h, (field,interval)


def check_row(row, h, l, hpoly, lpoly):
    d,n,mode = row['d'],row['n'],row['mode']
    m = row['measurements']
    a = n+Q(1,2)
    b = d-1 if mode else 0
    u,v = radical(a), radical(a+d-1)
    if row['wrong']:
        t = radical(a+d)
    elif mode:
        t = [(u[i]+v[i])/2 for i in (0,1)]
    else:
        t = [a/s for s in reversed(radical(a+1))]
    contains(m['t'],t)
    contains(m['limit'],[1/x for x in reversed(radical(d))])
    if not row['wrong']:
        z = radical(d-1)
        rad = [(d-1)/t[1-i]+2*z[i]*(v[i]-u[1-i])/(u[1-i]+v[i]) if mode else
               2*(d-1)/t[1-i]+2*z[i]*(v[i]/t[1-i]-1) for i in (0,1)]
        contains(m['jacobi_radius'],rad)
        if mode and d == 2:
            assert m['radius_equality'] == 'centered d=2, k=0'
            # b=1 and t=(v+u)/2. The only edge differs by (v-u)/(v+u).
            assert all(lo <= hi for lo,hi in zip([m['tridiag'][0],m['jacobi_radius'][0]],
                                                [m['jacobi_radius'][1],m['tridiag'][1]]))
        else:
            assert m['tridiag'][1] <= m['jacobi_radius'][0]
    else:
        assert 'jacobi_radius' not in m

    edges = []
    for k in range(d-1):
        e = radical((k+1)*(a+k))
        edges.append(gap((e[0]/t[1],e[1]/t[0]),radical(k+1)))
    contains(m['tridiag'],[(2*d-2-b)/t[1-i]+2*max(e[i] for e in edges) for i in (0,1)])
    gaps = []
    for root, ref in zip(l[row['model']],h[str(d)],strict=True):
        transformed = [y/(2*s) for y in root for s in t]
        gaps.append(gap(ref,(min(transformed),max(transformed))))
    contains(m['max_gap'],[max(g[i] for g in gaps) for i in (0,1)])
    assert m['max_gap'][1] <= m['tridiag'][0]
    for field,flag in [('tridiag','weyl_break'),('max_gap','gap_break')]:
        if m[flag]:
            assert m[field][0] >= m['limit'][1]
        else:
            assert m[field][1] < m['limit'][0]
    failures = []
    for j,x in enumerate(h[str(d-1)]):
        assert max(r*r for r in x) < 4*d-2
        ys = [2*s*r for s in t for r in x]
        if strict_sign(hpoly,x) != strict_sign(lpoly,(min(ys),max(ys))):
            failures.append(j)
    assert m['failed_extrema'] == failures
    if row['group'] == 'EFT-ON':
        assert not failures and m['jacobi_radius'][1] < m['limit'][0]
    return len(failures)


def reject(s):
    raise ValueError(s)


def main():
    assert __debug__
    data = json.loads((HERE/'receipt_jacobi.json').read_text(),parse_float=reject,parse_constant=reject)
    assert data['all_checks_ok'] and data['mission'] == 'P5-GRH-JACOBI-DISCHARGE'
    assert (1 << data['dyadic_bits']) == U
    eft = HERE.parents[1]
    research = eft/'RiemannHypothesis/Research'
    files = [research/'V331Promos/GRH19bAllDegreeRolleSturm.lean',
             research/'AllDegreeHermiteAndFactRatioEngine.lean',
             research/'GRH19bUniversalAllDegreeLaguerreHermiteODEBridge.lean',
             eft/'Topologies/EuclideanFractionSignatures.lean']
    assert data['sources'] == {p.name:sha256(p.read_bytes()).hexdigest() for p in files}
    hs,ls = data['hermite'],data['laguerre_scaled_y']
    assert set(hs) == {str(j) for d in DEGREES for j in (d,d-1)}
    h = {key:prove_model(v,int(key)) for key,v in hs.items()}
    l,expected = {},{}
    for d in DEGREES:
        for m in (0,1):
            start = d*d*d*(4-3*m)
            for n,band in ((0,'zero'),(d,'linear'),(d*d,'square'),(start,'start'),(2*start,'double')):
                key = f'{d},{m},{n}'
                l[key] = prove_model(ls[key],d,n,m*(d-1))
                for w in (False,True):
                    group = { (True,False): 'EFT-ON', (True,True): 'EFT-OFF-wrong',
                              (False,False): 'EFT-OFF-early', (False,True): 'EFT-OFF-early-wrong'}[n>=start,w]
                    expected[d,bool(m),n,w] = (group,band,key)
    assert l.keys() == ls.keys()
    counts = defaultdict(lambda:dict(cells=0,extrema=0,both=0,gap_break=0,sign_failure=0,
                                     failed_extrema=0,weyl_break=0))
    for row in data['rows']:
        d = row['d']
        group,band,key = expected.pop((d,row['mode'],row['n'],row['wrong']))
        assert (row['group'],row['band'],row['model']) == (group,band,key)
        k = check_row(row,h,l,hs[str(d)]['coefficients'],ls[key]['coefficients'])
        tally = counts[group]
        tally['cells'] += 1
        tally['extrema'] += d-1
        tally['failed_extrema'] += k
        tally['sign_failure'] += k>0
        for flag in ('weyl_break','gap_break'):
            tally[flag] += row['measurements'][flag]
        tally['both'] += k>0 and row['measurements']['weyl_break']
    assert not expected and data['summary'] == counts
    assert data['native_operator_receipts'] == dict(hermiteProbPoly=len(h),lagRead=len(l),
        factorialAnchor_prod=len(l),jacobiRadius=len(l),scaleJ=len(l),
        sorted_pairs=sum(v['cells']+v['extrema'] for v in counts.values()),
        sign_products=sum(v['extrema'] for v in counts.values()))
    print(f"Independent PASS. Bareiss and source evaluations for {len(h)+len(l)} polynomials,"
          f" {sum(map(len,h.values()))+sum(map(len,l.values()))} root brackets,"
          f" {len(data['rows'])} cells, {sum(v['extrema'] for v in counts.values())} extremum signs.")


if __name__ == '__main__':
    main()
