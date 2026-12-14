"""Independent exact checks via divisor pairs, square preimages and scaled integer margins."""
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / 'v3_33_DirectRH_HorizonHalfPlane_Lab/receipt_rh_horizon_halfplane.json'


def reject(text):
    raise ValueError(text)


def read(file):
    return json.loads(file.read_bytes(), parse_float=reject, parse_constant=reject)


def divisors(x):
    for d in range(1, isqrt(x)+1):
        u, rem = divmod(x, d)
        if rem == 0:
            yield d
            if d != u:
                yield u


def divisor_check(top, witness):
    # Use the inverse of the all-ones convolution and the exact square preimages of x.
    mob, f, mask = [0, 1], [0, 1], [False, True]
    channels = Counter()
    sf = 1
    for x in range(2, top+1):
        divs = list(divisors(x))
        mob.append(-sum(mob[d] for d in divs if d != x))
        least = min(d for d in divs if d > 1)
        f.append(-least*f[x//least])
        roots = [d for d in divs if x//d == (x//(d*d))*d]
        mask.append(roots == [1])
        assert (mob[x] != 0) == mask[x]
        sf += int(mask[x])*f[x]
        for m in roots:
            assert f[m*m]*f[x//(m*m)] == f[x]
            channels[min(m, 5)] += mob[m]*f[x]
        if x >= 9:
            assert channels[4] == 0
            assert sf == 1 + channels[1]+channels[2]+channels[3]+channels[5]
    assert (sf, sum(f)) == (witness['signed_partial'], witness['unmasked_partial'])
    return mask


def windows(rows, mask):
    assert len(rows) == 9
    for row in rows:
        l, u, cap = row['L'], row['U'], row['D']
        weights = {d: Fraction(-1 if d % 2 else 1, d+1) for d in range(1, cap+1) if mask[d]}
        direct = sum(weights[d] for x in range(l+1, u+1) for d in divisors(x) if d in weights)
        main = (u-l)*sum(w/d for d, w in weights.items())
        assert (str(main), str(direct-main), str(direct)) == (row['main'], row['edge'], row['total'])
        # Integral specialization s = -2 of the phase148 sawtooth transfer.
        lhs = sum(d*d*d for x in range(l+1, u+1) for d in divisors(x) if d in weights)
        assert lhs == sum(d*d*(u-l + l % d - u % d) for d in weights)


def micros(x):
    quotient = Decimal(x)*1000000
    assert int(quotient) == quotient
    return int(quotient)


def horizon_check(grid, result):
    # Independent pi bracket using arctan(1/2)+arctan(1/3) = pi/4.
    lo = hi = Fraction(0)
    for d in (2, 3):
        b, parts = d, []
        for k in range(33):
            parts.append(Fraction(4 if k % 2 == 0 else -4, (2*k+1)*b))
            b *= d*d
        lo += sum(parts[:-1])
        hi += sum(parts)
    rows = grid['horizon_cells']
    times = {a['height_label']: Fraction(a['t']) for a in rows.values()}
    counts = {str(c): Counter() for c in (1, 2, 4, 9, 16, 81)}
    for row in grid['part3_fiber_decomposition'].values():
        t, c, q = times[row['height_label']], row['c'], row['q_max']
        k = -((-t)//(2*hi))
        x = 3*(k*(k+1)//2)*c
        r = isqrt(x)
        assert q == r - int(x < r*(r+1))
        cc = counts[str(c)]
        cc['rows'] += 1
        for m in (2, 3):
            ratio = Fraction(row[f'Q_div{m*m}_over_saddle'])
            delta = Fraction(5051, 100000000)
            v = q//m//m
            assert ratio-delta <= 2*lo*v/t <= 2*hi*v/t <= ratio+delta
            cross = (q >= m*m*k)
            assert cross == (2*lo*v >= t)
            if cross:
                assert 2*m*m*m*m*k <= 3*c*(k+1)
            cc[str(m)] += int(cross)
    assert counts == result['quartic_crossings']
    n = 0
    for profile, receipt in result['printed_grid']['profiles'].items():
        gains, passes, endpoints = [], [], 0
        for key, a in rows.items():
            schemes = a['profiles'][profile]['schemes']
            v = schemes['wave_W900']
            gains.append(micros(v['jointHead_by_q0']['q0_2']['M_re'])+micros(v['OFF2_packet_ball'])-1000000)
            if a['c'] != 1:
                continue
            for sch in ('wave_W900','fLogQ_rung'):
                for key0 in ('q0_2','q0_30','q0_900'):
                    head = schemes[sch]['jointHead_by_q0'][key0]
                    assert 1000000-micros(head['ON_ball']) <= micros(head['M_re']) <= micros(head['M_abs'])
                    n += 1
            h = schemes['fLogQ_rung']['jointHead_by_q0']['q0_900']
            passes.append((micros(h['M_abs']), key, h['M_abs']))
            endpoints += int(a['q_max'] <= 900)
        assert len(gains) == 148 and min(gains) > 0 and len(passes) == 32 and min(passes)[0] > 0
        assert receipt['c1_floor'] == list(min(passes)[1:]) and receipt['c1_empty_tail'] == endpoints == 12
        assert Fraction(min(gains), 1000000) == Fraction(receipt['least_gain'])
    assert n == result['printed_grid']['c1_requested_hierarchy_checks'] == 384


def main():
    assert __debug__
    result = read(HERE/'receipt_mabs.json')
    digest = sha256(DATA.read_bytes()).hexdigest()
    assert result['source_sha256'] == digest
    assert (HERE/'survey_audit.txt').read_text().splitlines() == [
        f'Run {i} All original grid fields match {DATA.stat().st_size} {digest}' for i in (1, 2)]
    a = result['placement']
    x = a['W']*a['t']+a['r']
    assert x == a['x'] == a['d']*a['u']+a['rem'] == a['R']*a['S']*a['S']*a['C']*a['C']*a['C']
    grid = read(DATA)
    top = max(row['q_max'] for row in grid['part3_fiber_decomposition'].values())
    assert result['peel']['Q_max'] == top
    mask = divisor_check(top, result['peel'])
    windows(result['windows'], mask)
    horizon_check(grid, result)
    checks = read(HERE/'analytic_audit.txt')
    c = checks['analytic']
    assert c['ok'] and c['horizon_cells_checked'] == 148 and checks['decimal68']['ok']
    assert c['core_rows_verified'] == 592 and c['scheme_rows_verified'] == 1184
    assert c['fiber_rows_verified'] == 120 and all(not v for k, v in c.items() if 'mismatches' in k)
    for profile, row in result['printed_grid']['profiles'].items():
        rec = c['c1_pass_count_recount'][profile]
        assert row['c1_counts'] == {
            'M_abs_900_fLogQ_rung': rec['ON_abs_q0_900_fLogQ'],
            'M_abs_900_wave_W900': rec['ON_abs_q0_900_W900'],
            'M_re_900_fLogQ_rung': rec['ON_re_q0_900_fLogQ'],
            'M_re_900_wave_W900': rec['ON_re_q0_900_W900'],
            'M_re_2_W900': rec['ON_re_q0_2_W900'], 'M_re_30_W900': rec['ON_re_q0_30_W900'],
            'ON_ball_2_W900': rec['ON_ball_q0_2_W900'], 'OFF2_ball_W900': rec['OFF2_ball_W900']}
    print(f'Independent PASS. 9 windows, Q=9..{top}, 120 fibers, 384 inequalities, 148 cells, 32/32 per taper.')


if __name__ == '__main__':
    main()
