"""Exact physical twin rails, orthogonal weights and cyclic survival tails."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import accumulate
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
WAVES = HERE.parent / "TwinWakeAndBitmapRuns/receipt_twin_wake_bitmap.json"
LAB = HERE.parent / "v3_34_TwinPrimes_SeamC_Transfer_Lab/receipt_tp_seam_c_transfer.json"
RAYS = tuple(map(F, ("1/10", "1/2", "13/20", "9/10", "99/100")))
TILTS = tuple(map(F, ("1/100", "1/10", "1/4", "2/5", "1/2", "3/5", "13/20")))
UNIT = int("1" + "0"*40)


def reject(x):
    raise ValueError(x)


def read(path):
    return json.loads(path.read_bytes(), parse_float=reject, parse_constant=reject)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def text(f):
    return f"{f.numerator}/{f.denominator}"


def enclosed(value, box):
    assert F(box["dec_lo"]) <= value <= F(box["dec_hi"]), (value, box)
    if "rat" in box:
        assert value == F(box["rat"])


def pulse(p, x):
    assert x > 0
    return x//p - (x-1)//p


def stages(end):
    """#171 promote a frozen bank only through the certified square horizon."""
    limit, bank = 2, [2]
    while limit < end:
        top = min(limit*limit, end)
        bank = bank + [x for x in range(limit+1, top+1)
                       if all(p*p > x or not pulse(p, x) for p in bank)]
        limit = top
    return bank[2:]


def clear(p, k):
    return not (pulse(p, 6*k-1) or pulse(p, 6*k+1))


def marks(p):
    hit = [k for k in range(1, p+1) if not clear(p, k)]
    assert hit == [(p+1)//6, p-(p+1)//6]
    return hit


def arcs(p):
    i, j = marks(p)
    return 2*i, j-i


def comb(p, strikes):
    # q times center, obtained on the physical TwinMinus / TwinPlus rails.
    c = [2-p*int(k in strikes) for k in range(p)]
    assert sum(c) == 0
    cov = [F(sum(x*c[(k+h) % p] for k, x in enumerate(c)), p*p*p)
           for h in range(1, p+1)]
    prefix = list(accumulate(-p*p*x for x in cov))
    assert prefix[-1] == 0 and all(t.denominator == 1 for t in prefix)
    return cov, list(map(int, prefix))


def rays(r, p):
    v = [F(1)]
    for _ in range(p):
        v.append(v[-1]*r)
    return v


def transform(p, r, kernel=None):
    a, b = arcs(p)
    lag, prefix = kernel or comb(p, marks(p))
    t = rays(r, p)
    f = sum(x*y for x, y in zip(lag, t[1:]))
    assert -p*p*f == (1-r)*sum(x*y for x, y in zip(prefix, t[1:]))
    value = f/(1-t[p])
    closed = -4*r/(p*p*(1-r)) + (t[a]+t[b]+2*t[p])/(p*(1-t[p]))
    floor = F(4 if p >= 17 else 1, p*p)*r*(1-t[p-1])/(1-t[p])
    assert value == closed and value <= -floor < 0
    return value, floor, f


def local(p, source):
    a, b = arcs(p)
    kernel = comb(p, marks(p))
    pref = kernel[1]
    assert pref == [4*h-p*((a <= h)+(b <= h)+2*(h == p)) for h in range(1,p+1)]
    assert sum(pref[:-1]) == p*(p-2) and min(pref[:-1]) >= (4 if p >= 17 else 1)
    assert source["p"] == p and source["minimum"] == min(pref[:-1])
    wrong, low = comb(p, [0,1])
    entries = []
    assert len(source["rays"]) == len(RAYS)
    for r, ref in zip(RAYS, source["rays"]):
        val, mass, raw = transform(p, r, kernel)
        t = rays(r, p)
        off = sum(x*y for x, y in zip(wrong, t[1:]))/(1-t[-1])
        cut = (raw-kernel[0][-1]*t[-1])/(1-t[-1])
        assert (r, val, cut, off) == tuple(F(*ref[k]) for k in
                                            ("r", "period", "truncated", "wrong_span"))
        if r == RAYS[0]:
            assert off > 0 and low[0] < 0
        entries.append(dict(r=text(r), F=text(val), floor_mass=text(mass),
                            magnitude_over_floor=text(-val/mass), wrong_span=text(off),
                            closed_error="0/1"))
    return dict(p=p, spans=[a,b], minimum=min(pref[:-1]), prefix_mass=sum(pref[:-1]),
                prefix_error=text(F(sum(pref[:-1])-p*(p-2))), rays=entries)


def physical_lifts(primes, through=19):
    """#163. Each old live k is promoted to j*W+k with its actual two quotients."""
    slots, period = [1], 1
    for p in primes:
        if p > through:
            return
        old, slots = slots, []
        strikes = marks(p)
        for j in range(p):
            for k in old:
                x = j*period+k
                # strike_clock_lift at A=period, q=p, k=x. The period endpoint
                # maps to slot zero in the next block, with its carry retained.
                quotient, phase = divmod(x,p)
                carry, digit = divmod(quotient,period)
                addr = phase+p*digit
                assert period*p*carry+addr == x and 0 <= addr < period*p
                live = addr % p not in strikes
                assert live == clear(p,x)
                if live:
                    slots.append(x)
        period *= p
        assert len(slots) == len(old)*(p-2)
        gaps = [b-a for a,b in zip(slots, slots[1:]+[period+slots[0]])]
        yield p, gaps, slots[0]


def hist(gaps):
    return Counter(zip(gaps, gaps[1:]+gaps[:1]))


def matrix(p, pairs):
    """Integer kernel n * joint - left * right, indexed by positive thresholds."""
    a, b = arcs(p)
    n = sum(pairs.values())
    w = sum(i*c for (i,_),c in pairs.items())
    k = max(i for i,_ in pairs)
    assert all(c > 0 for c in pairs.values())
    assert all(sum(c for (i,j),c in pairs.items() if i == t) ==
               sum(c for (i,j),c in pairs.items() if j == t) for t in range(1,k+1))
    s = [[0]*(k+2) for _ in range(k+2)]
    for i in range(k, 0, -1):
        row = 0
        for j in range(k, 0, -1):
            row += pairs.get((i,j),0)
            s[i][j] = row+s[i+1][j]
    assert sum(z[1] for z in s) == w
    cells = [(i,j,n*s[i][j]-s[i][1]*s[1][j],"SMR"[(a <= i+j)+(b <= i+j)])
             for i in range(1,k+1) for j in range(1,k+1)]
    return n, w, k, cells, pairs


def gains(lam, k):
    """Exactly the v3.34 rational lower grid."""
    assert 0 <= lam <= F(13,20)
    term, total = F(1), F(1)
    for j in range(1,51):
        term *= lam/j
        total += term
    base = UNIT*total//1
    grid = [UNIT]
    for _ in range(k):
        grid.append(grid[-1]*base//UNIT)
    return [x-UNIT for x in grid]


def evaluate(m, lam):
    n, _, k, cells, pairs = m
    g = gains(lam,k)
    weight = [0]+[g[i]-g[i-1] for i in range(1,k+1)]
    assert min(weight[1:]) > 0
    inc = sum(c*g[i] for (i,_),c in pairs.items())
    prod = sum(c*g[i]*g[j] for (i,j),c in pairs.items())
    cov = n*prod-inc*inc
    z, counts, island = Counter(), Counter(), []
    for i,j,d,zone in cells:
        val = d*weight[i]*weight[j]
        if val:
            key = zone + ("+" if val > 0 else "-")
            counts[key] += 1
            z[key] += val
            if key == "S+":
                island.append([i,j])
    assert sum(z.values()) == cov
    var = F(inc,n*UNIT)
    den = inc*inc
    beta = {t+s:F(z[t+s],den) for t in "SMR" for s in "+-"}
    raw = F(cov,n*n*UNIT*UNIT)
    assert sum(beta.values()) == raw/(var*var)
    return dict(M=1+var, energy=var*var, gapCov=raw, beta_eff=sum(beta.values()),
                beta_plus=sum(beta[t+"+"] for t in "SMR"),
                beta_minus=sum(beta[t+"-"] for t in "SMR"),
                zones=beta, counts=counts, S_positive=island)
