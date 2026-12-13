"""Native pulse, source registers, signed weights and the shifted fiber operator."""
from fractions import Fraction as F
from math import isqrt


def pulse(d, x):
    return x//d - (x-1)//d


def saw(d, x):
    return F(x % d, d)


def repeat(a, k):
    b = 1
    for _ in range(k):
        b *= a
    return b


def sources(top, ops):
    """Promote each prime from the smaller source bank. Retain actual R,S,C registers."""
    bank = []
    for x in range(2, isqrt(top)+1):
        if not any(pulse(p, x) for p in bank if p*p <= x):
            bank.append(x)
    mu, f = [0], [0]
    for x in range(1, top+1):
        hits, u = {}, x
        for p in bank:
            if p*p > u:
                break
            if pulse(p, x):
                e = 0
                while pulse(p, u):
                    e += 1
                    u //= p
                hits[p] = e
        if u > 1:
            hits[u] = 1
        r = s = c = 1
        for p, e in hits.items():
            cb = min(e % 2, e//2)
            r *= repeat(p, e % 2 - cb)
            s *= repeat(p, e//2 - cb)
            c *= repeat(p, cb)
        assert x == r*s*s*c*c*c
        assert all((p in hits) == bool(pulse(p, x)) for p in bank)
        assert all(bool(pulse(p*p, x)) == bool(pulse(p, s*c)) for p in bank)
        mu.append((1 - 2*(len(hits) % 2)) if s*c == 1 else 0)
        f.append(x * (1 - 2*(sum(hits.values()) % 2)))
        if x == 1080:
            assert (r, s, c) == (5, 1, 6)
    ops['support_and_square_source'] = top*len(bank)
    return mu, f, bank


def cycles(mu, bank, ops):
    windows = [(0, 0, 16), (0, 1, 1), (0, 36, 36), (29, 119, 30), (36, 36, 0),
               (107, 331, 64), (899, 1080, 90), (900, 1800, 210), (1789, 2715, 900)]
    result = []
    for lower, upper, cap in windows:
        main = edge = direct = F(0)
        for d in range(1, cap+1):
            count = 0
            for x in range(lower+1, upper+1):
                hit = pulse(d, x)
                assert d*hit == 1 + (x-1) % d - x % d
                count += hit
            ops['bPulse'] += upper-lower
            eps = saw(d, lower) - saw(d, upper)
            assert abs(eps) <= F(d-1, d) < 1
            assert count == upper//d - lower//d == F(upper-lower, d) + eps
            w = mu[d]*mu[d] * F(1 - 2*(d % 2), d+1)
            main += w*F(upper-lower, d)
            edge += w*eps
            direct += w*count
            for k in (0, 1, 7):
                end = lower+k*d
                assert saw(d, lower) == saw(d, end) and end//d - lower//d == k
                ops['period_zero'] += 1
            for p in bank[:6]:
                for x in (lower, upper):
                    assert saw(p*d, x) == saw(d, x)/p + saw(p, x//d)
                    ops['lifted_remainder_eq'] += 1
        assert direct == main + edge
        ops['sqFree_sawtooth_block_sum'] += 1
        result.append(dict(L=lower, U=upper, D=cap, main=str(main), edge=str(edge), total=str(direct)))
    return result


def peel(mu, f, ops):
    h, sf = [0], [0]
    for i in range(1, len(f)):
        h.append(h[-1] + f[i])
        sf.append(sf[-1] + mu[i]*mu[i]*f[i])
    for q in range(9, len(h)):
        assert mu[4]*f[16]*h[q//16] == 0
        rhs = h[q] - f[4]*h[q//4] - f[9]*h[q//9]
        for m in range(5, isqrt(q)+1):
            span = q//(m*m)
            assert span <= q//25
            rhs += mu[m]*f[m*m]*h[span]
        assert rhs == sf[q]
        ops['m2Term_four_eq_zero'] += 1
        ops['fiber_tail_five_cutoff'] += max(0, isqrt(q)-4)
        ops['sqFree_fiber_peel_two_three'] += 1
    return dict(Q_min=9, Q_max=len(f)-1, signed_partial=sf[-1], unmasked_partial=h[-1])
