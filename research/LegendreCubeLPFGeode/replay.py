"""#171 stage generation, #010 / #163 two-axis replay and #168 exact rank sums."""
from hashlib import sha256
from math import comb, isqrt, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import subprocess

HERE = Path(__file__).resolve().parent
LAB = HERE.parent / 'v3_36B_Legendre_Shield_Survey2_Lab'
REF = LAB / 'receipt_leg_shield_survey2.json'
CAPS = ('Cap1_PerPair_ActiveWheelCeil', 'Cap2_Exact_UnitB', 'Cap3a_GEM07c_YRoughB',
        'Cap3b_GEM07c_Bonf2', 'Cap3c_GEM07c_Bonf4')


def reject(x):
    raise ValueError(x)


def icbrt(x):
    a, b = 0, 1
    while b*b*b <= x:
        b *= 2
    while a+1 < b:
        c = (a+b)//2
        if c*c*c <= x:
            a = c
        else:
            b = c
    return a


def generated(n):
    # genPrimorial 0 = 2. Generate the next head by least surviving lane.
    head = [2]
    while len(head) <= n+1:
        r = head[-1] + 1
        while any(r//d != (r-1)//d for d in head):
            r += 1
        head.append(r)
    return prod(head[:-1]), head[-2], head[-1]


def stage(a):
    n, h = a['stage_n'], a['h']
    W, base, q = generated(n)
    T = ((h+1)*(h+1)*q*q*W+3)//4
    U = (T+h)*W-1
    z = icbrt(U)
    y = icbrt(U//(z+1))
    assert (W, q, T, U, z) == tuple(a[k] for k in ('W', 'q', 'T', 'U', 'z'))
    assert y == a['ray_values']['y_cube_all']
    assert (z+1)*y*y*y <= U < (z+1)*(y+1)*(y+1)*(y+1)
    assert U*U < prod([3*isqrt(W)+1]*9)
    assert base <= y <= min(3*isqrt(W), z) == a['admissible_cap']
    assert h*W < (z+1)*(y+1)
    r, v = isqrt(2*z), isqrt(z)
    assert v == icbrt(isqrt(U)) and prod([v]*6) <= U < prod([v+1]*6)
    gate = (r+1)*(r+1) <= 2*(z+1)
    assert gate == (r < isqrt(2*(z+1)))
    return dict(n=n, W=W, base=base, q=q, h=h, T=T, U=U, z=z, y=y,
                cap=min(3*isqrt(W), z), stride_floor=(z+1)*(y+1), width=h*W,
                dyadic_square_ray=r, wide_redundancy_threshold=gate, sixth_root=v,
                source_boundary=U//((y+1)*(y+1)*(y+1)),
                depth4_sufficient=(y+1)*(y+1) <= prod([q]*5))


def placement(scans, profiles):
    limit = max(isqrt(a['U']) for a in profiles)
    rows, examples, lines = {}, {}, [str(limit)]
    for p in profiles:
        W = p['W']
        s = scans[W]
        y = s['ray_values']['y_cube_all']
        sample = p['by_y'][str(y)]['transposed_verify_block']['t']
        assert y == p['head_labels']['y_cube_all'] and p['h'] == 2
        assert (y+1)*(y+1) <= min(limit, prod([p['q']]*5))
        rows[W] = {}
        for lo, hi in s['slices']:
            lines.append(f"{W} {p['q']} {p['z']} {y} {max(s['fresh'],lo)} {hi} {sample}")
    root = HERE/'.work'
    root.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=root) as folder:
        binary = Path(folder)/'placed'
        env = dict(os.environ, TMPDIR=folder)
        subprocess.run(['g++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror',
                        HERE/'placed_replay.cpp', '-o', binary], env=env, cwd=folder, check=True)
        raw = subprocess.check_output([binary], input=('\n'.join(lines)+'\n').encode(),
                                      env=env, cwd=folder)
    for line in raw.splitlines():
        kind, *fields = line.split()
        W, *v = map(int, fields)
        if kind == b'example':
            keys = 'wave slot x p u a b U_div_a U_rem_a digit rem'.split()
            assert W not in examples
            examples[W] = dict(zip(keys, v, strict=True))
            continue
        t, *values = v
        assert kind == b'block' and len(values) == 11 and t not in rows[W]
        rows[W][t] = values
    return rows, examples, sha256(raw).hexdigest()


def geode(deg, r):
    b = sum((-1 if j % 2 else 1)*comb(r, j) for j in range(deg+1))
    assert b == (1 if not r else comb(r-1, deg))
    return b


def compare(scan, ref, rows, example):
    W, y = ref['W'], ref['head_labels']['y_cube_all']
    prof = ref['by_y'][str(y)]
    pin = prof['transposed_verify_block']
    env = prof['envelopes']
    highest, sums, passes = {}, dict.fromkeys(CAPS, 0), dict.fromkeys(CAPS, 0)
    blocks, total, spill, diagonals, max_b = 0, 0, 0, 0, 0
    ranks = [0]*5
    sample = None
    for lo, hi in scan['slices']:
        for t in range(max(lo,scan['fresh']),hi+1):
            P, pairs, unit, primes, diag, high, *hist = rows.pop(t)
            L = t*W
            k = isqrt(L)
            if not (k*k < L and L+2*W <= (k+1)*(k+1)):
                continue
            assert P > 0 and unit == sum(hist) and hist[0] == primes
            assert high < (y+1)*(y+1)
            blocks += 1
            total += P
            spill += primes
            diagonals += diag
            max_b = max(high, max_b)
            ranks = [a+b for a,b in zip(ranks,hist,strict=True)]
            g2,g4 = [sum(count*geode(deg,r) for r,count in enumerate(hist)) for deg in (2,4)]
            assert pairs >= unit >= g2 >= g4 == primes
            assert g2-primes == hist[3]+3*hist[4]
            vals = dict(zip(CAPS,(pairs,unit,primes,g2,g4),strict=True))
            for key, count in vals.items():
                sums[key] += count
                passes[key] += int(count < P)
                if key not in highest or count*highest[key]['den'] > highest[key]['num']*P:
                    highest[key] = dict(t=t,num=count,den=P)
            if t == pin['t']:
                assert P == pin['blockPure'] and all(pin[c] == vals[c] for c in CAPS)
                assert primes == pin['shieldSpill'] == pin['omega2_from_factor_tile']
                assert primes == pin['omega2_from_transposed_ap_sum']
                sample = dict(t=t, blockPure=P, shieldSpill=primes, diagonal=diag,
                              ranks_0_to_4=hist, caps=vals, address=example)
    assert not rows and sample and blocks == ref['fg_blocks'] and total == ref['fg_sum_P']
    assert spill == prof['fg_sum_omega2'] == prof['fg_sum_shieldSpill']
    for c in CAPS:
        mx, avg = env[c]['max_Cap_over_blockPure'],env[c]['mean_Cap_over_blockPure']
        assert highest[c]['num']*mx['den'] == highest[c]['den']*mx['num']
        assert sums[c] == avg['num'] and total == avg['den']
        assert passes[c] == env[c]['below_blockPure_blocks']
    return dict(W=W, y=y, q=ref['q'], z=ref['z'], exhaustive=ref['exhaustive'],
                h=2, blocks=blocks, blockPure_sum=total, shieldSpill_sum=spill,
                max_b=max_b, diagonals=diagonals, ranks_0_to_4=ranks, sample=sample,
                below_P=passes, maxima=highest, totals=sums)


def main():
    assert __debug__
    raw = REF.read_bytes()
    digest = sha256(raw).hexdigest()
    assert digest == '043ab6da331ce5a4e752ec6c6c91ea1e08ab22f5bea838726fc332cac856f185'
    src = json.loads(raw, parse_float=reject, parse_constant=reject)
    scans = src['probe_2_1_polynomial_head_rays']
    prof = src['probe_2_2_p_profile_and_discrete_caps']
    stages = [stage(s) for s in scans]
    index = {s['W']:s for s in scans if s['h'] == 2}
    assert len(stages) == 12 and [r['W'] for r in prof] == [210,2310,30030,510510]
    rows, examples, signature = placement(index, prof)
    checks = [compare(index[a['W']],a,rows[a['W']],examples[a['W']]) for a in prof]
    counts = dict(genPrimorial=len(stages), scan_stride_floor=len(stages),
                  blockPure=sum(r['blocks'] for r in checks),
                  unitB_single_digit=sum(r['totals'][CAPS[1]] for r in checks),
                  spill_eq_prime_cap_card=sum(r['shieldSpill_sum'] for r in checks),
                  even_geode_excess=sum(r['totals'][CAPS[3]]-r['shieldSpill_sum'] for r in checks))
    out = dict(mission='P4-LEG-V336C-CUBE-LPF-GEODE', all_checks_ok=True,
               native_operator_receipts=counts, stage_checks=stages, profile_checks=checks,
               survey_sha256=digest, physical_stream_sha256=signature,
               closure='OPEN', required='∀ n, 3 ≤ n → ShieldPass n 2')
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
