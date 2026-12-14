"""Exact GEM-04 and #148 replay. All upstream numerical comparisons use printed decimals."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

from exact_blocks import cycles, peel, pulse, repeat, sources

HERE = Path(__file__).resolve().parent
GRID = HERE.parent / 'v3_33_DirectRH_HorizonHalfPlane_Lab/receipt_rh_horizon_halfplane.json'
PIN = 'b9d74f1309f24c05de4996b393b0cc2380332a243c2423861ec7ff6a789fd208'
HORIZONS = (1, 2, 4, 9, 16, 81)
PROFILES = ('w5__ring_148', 'w_fLogQ_conv__ring_148')


def reject(s):
    raise ValueError(s)


def atan_interval(d):
    # Consecutive alternating partial sums enclose arctan(1/d).
    a, u = F(0), F(1, d)
    for j in range(18):
        a += u/(2*j+1)
        u /= -d*d
    return a, a + u/37


def pi_interval():
    l, h = atan_interval(5)
    x, y = atan_interval(239)
    return 16*l-4*y, 16*h-4*x


def quartic(cells, fibers, ops):
    lo, hi = pi_interval()
    times = {a['height_label']: F(a['t']) for a in cells.values()}
    reached = {c: Counter() for c in HORIZONS}
    for row in [*cells.values(), *fibers.values()]:
        t, c, q = times[row['height_label']], row['c'], row['q_max']
        s = 1 + t//(2*lo)
        assert 2*(s-1)*hi < t <= 2*s*lo
        strict = c*s*(s+1)
        end = 3*strict//2
        assert q == end//(isqrt(end)+1)
        if 'k_hor' in row:
            assert (s, strict, end, isqrt(end)) == tuple(row[k] for k in ('k_hor','X_strict','X_end','S_end'))
            fields = ('Q_over_saddle', 'Q_div4_over_saddle', 'Q_div9_over_saddle')
        else:
            assert isqrt(q) == row['sqrt_q_max']
            fields = tuple('Q_div'+str(k)+'_over_saddle' for k in (1, 4, 9, 25))
            reached[c]['rows'] += 1
            for m in (2, 3):
                reached[c][str(m)] += int(q//(m*m) >= s)
                check_magnitude(m, row)
                ops['fiber_magnitude_interval'] += 1
        for d, key in zip((1, 4, 9, 25), fields):
            # v3.33 prints six decimals before the final four-decimal serialization.
            y, err = F(row[key]), F(5051, 100000000)
            assert y-err <= (q//d)*2*lo/t <= (q//d)*2*hi/t <= y+err, (row['height_label'], c, key)
            ops['saddle_ratio'] += 1
        effective = (q*q+s*s-1)//(s*s)
        for m in range(1, isqrt(q)+1):
            if s <= q//(m*m):
                assert m*m*m*m <= effective and 2*m*m*m*m*s <= 3*c*(s+1)
                ops['pronic_quartic_horizon'] += 1
        for scale in HORIZONS:
            top = isqrt(scale*s*s)
            for m in (1, 2, 3, 4, 5):
                assert (s <= top//(m*m)) == (m*m*m*m <= scale)
                ops['quartic_horizon_necessary'] += 1
    assert all(stat['rows'] == 20 for stat in reached.values())
    return {str(c): stats for c, stats in reached.items()}


def check_magnitude(m, row):
    # |F_m| m^(2 sigma) = |zeta-H|, checked by clearing the rational exponent.
    power = 2*F(row['sigma_label'])
    extra = F(500001, 1000000000000)
    a = F(row['abs_F_m'+str(m)])
    b = F(row['abs_zeta_minus_H_Qdiv'+str(m*m)])
    num, den = power.numerator, power.denominator
    factor = repeat(m, num)
    assert repeat(max(0, a-extra), den)*factor <= repeat(b+extra, den)
    assert repeat(a+extra, den)*factor >= repeat(max(0, b-extra), den)


def compare(cells, ops):
    tiers = 0
    result = {}
    for profile in PROFILES:
        tallies = Counter()
        margins = []
        differences = []
        for name, a in cells.items():
            schemes = a['profiles'][profile]['schemes']
            wave = schemes['wave_W900']
            two = wave['jointHead_by_q0']['q0_2']
            gain = F(two['M_re']) - (1 - F(wave['OFF2_packet_ball']))
            differences.append(gain)
            if a['c'] == 1:
                tallies['OFF2_ball_W900'] += int(F(wave['OFF2_packet_ball']) < 1)
                tallies['ON_ball_2_W900'] += int(F(two['ON_ball']) < 1)
                tallies['M_re_2_W900'] += int(F(two['M_re']) > 0)
                tallies['M_re_30_W900'] += int(F(wave['jointHead_by_q0']['q0_30']['M_re']) > 0)
            for scheme, s in schemes.items():
                for head in s['jointHead_by_q0'].values():
                    q0 = head['q0_requested']
                    assert head['q0_eff'] == min(a['q_max'], q0)
                    assert (head['n_tail_packets'] == 0) == (q0 >= a['q_max'])
                    ball, re, ab, tail, headnorm, real = (
                        F(head[k]) for k in ('ON_ball', 'M_re', 'M_abs', 'tail_packets_L1',
                                             'abs_jointHead', 'Re_one_plus_jointHead'))
                    assert 1-ball <= re <= ab and tail >= 0
                    assert head['M_abs_pos'] == (ab > 0) and head['M_re_pos'] == (re > 0)
                    # Reconstruct the radius from independent real and norm fields.
                    # Use outward enclosures for the printed six-decimal coordinates.
                    e = F(500001, 1000000000000)
                    assert abs(headnorm+tail-ball) <= 3*e and abs(real-tail-re) <= 3*e
                    lower, upper = max(0, ab+tail-2*e), ab+tail+2*e
                    assert lower*lower <= (headnorm+e)*(headnorm+e) + 2*(real+e)-1
                    assert upper*upper >= max(0, headnorm-e)*max(0, headnorm-e) + 2*(real-e)-1
                    ops['three_tier_nonvanishing_hierarchy'] += 1
                    if a['c'] == 1 and scheme in ('wave_W900','fLogQ_rung') and q0 in (2,30,900):
                        tiers += 1
                        if q0 == 900:
                            tallies['M_abs_900_'+scheme] += int(ab > 0)
                            tallies['M_re_900_'+scheme] += int(re > 0)
                            if scheme == 'fLogQ_rung':
                                margins.append((ab, name, head['M_abs'], head['n_tail_packets']))
        assert len(margins) == 32 and min(margins)[0] > 0
        assert sum(g > 0 for g in differences) == 148
        low = min(margins)
        nonempty = min(x for x in margins if x[3])
        result[profile] = dict(c1_counts=tallies, c1_floor=[low[1], low[2]],
            c1_nonempty_floor=[nonempty[1], nonempty[2]], c1_empty_tail=sum(x[3]==0 for x in margins),
            strictly_beats_OFF2=len(differences), least_gain=str(min(differences)))
    assert tiers == 384
    return dict(profiles=result, c1_requested_hierarchy_checks=tiers)


def main():
    raw = GRID.read_bytes()
    assert __debug__ and sha256(raw).hexdigest() == PIN
    d = json.loads(raw, parse_float=reject, parse_constant=reject)
    cells, fibers = d['horizon_cells'], d['part3_fiber_decomposition']
    assert d['all_checks_ok'] and (len(cells), len(fibers)) == (148, 120)
    ops = Counter()
    top = max(row['q_max'] for row in [*cells.values(), *fibers.values()])
    mu, f, bank = sources(top, ops)
    address = 900 + 180
    assert pulse(30, address) and divmod(address, 30) == (36, 0)
    assert (mu[30], mu[36]) == (-1, 0)
    out = dict(mission='P5-RH-MABS-FIBER-SAWTOOTH', source_sha256=PIN, horizon_cells=len(cells),
               fiber_rows=len(fibers), windows=cycles(mu, bank, ops), peel=peel(mu, f, ops),
               quartic_crossings=quartic(cells, fibers, ops), printed_grid=compare(cells, ops),
               placement=dict(W=900, t=1, r=180, x=address, d=30, u=36, rem=0, R=5, S=1, C=6),
               native_operator_receipts=ops, all_checks_ok=True,
               scope='Exact rational windows and integer fibers. Finite rounded analytic grid. Direct RH open.')
    print(json.dumps(out, sort_keys=True, indent=2, allow_nan=False))


if __name__ == '__main__':
    main()
