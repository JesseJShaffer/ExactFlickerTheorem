"""Independent physical factor reads. No imports from the survey or this room's producer."""
from bisect import bisect_right
from collections import Counter
from math import isqrt, prod
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def reject(value):
    raise ValueError(value)


def read(p):
    return json.loads(p.read_bytes(), parse_float=reject, parse_constant=reject)


def pulse(d, x):
    return x//d - (x-1)//d


def complete_bank(T):
    # Recursive square horizon on the positive odd lane, preserving prime-self.
    if T < 4:
        return [p for p in (2,3) if p <= T]
    head = complete_bank(isqrt(T))
    dead = bytearray(T//2 + 1)
    for p in head[1:]:
        first = (p*p-1)//2
        for lane in range(first, len(dead), p):
            dead[lane] = 1
    return [2] + [2*j+1 for j in range(1,(T+1)//2) if not dead[j]]


def window(L,U,d):
    assert 0 <= U+1-L <= d
    digit, rem = divmod(U,d)
    actual = list(range((L+d-1)//d, U//d+1))
    assert actual == ([digit] if rem < U+1-L else [])
    return actual


def direct(W, q, z, y, t, bank):
    L, U = t*W, (t+2)*W-1
    base = bank[:bisect_right(bank,q-1)]
    assert prod(base) == W and (z+1)*(y+1) > 2*W
    units = [r for r in range(1,W) if not any(pulse(d,r) for d in base)]
    rem = {w*W+r:w*W+r for w in (t,t+1) for r in units}
    support = {x:[] for x in rem}
    for d in bank[len(base):bisect_right(bank,isqrt(U))]:
        start = max(d,(L-1)//d+1)
        for u in range(start+(1-start%2),U//d+1,2):
            x = d*u
            if x not in rem:
                continue
            c = rem[x]
            assert pulse(d,c)
            while pulse(d,c):
                c //= d
                support[x].append(d)
            rem[x] = c
    # Read Ω(u) directly, then re-index by a without coalescing different p.
    mid = bank[len(base):bisect_right(bank,y)]
    pure, diag, hist, key, leaks, prime_b = 0,0,Counter(),{},set(),set()
    for x, fac in support.items():
        if rem[x] > 1:
            fac.append(rem[x])
        assert prod(fac) == x and fac == sorted(fac)
        if len(fac) == 1:
            pure += 1
            continue
        for p in set(fac):
            if p <= z or x < 2*p*p:
                continue
            co = list(fac)
            co.remove(p)
            u = prod(co)
            if co[0] > y and len(co) > 1:
                assert len(co) == 2
                leaks.add((p,u))
            for a in set(co):
                if a <= y or a*a > u:
                    continue
                b = u//a
                assert (a,p) not in key and a*b == u
                assert window(L,U,p*a) == [b]
                assert (U//a)//p == b and U%a+a*(U//a%p) == U-x
                assert max(a,(2*p+a-1)//a) <= b and b < (y+1)*(y+1)
                key[a,p] = b
                diag += a == b
                rank = sum(pulse(d,b) for d in mid)
                hist[rank] += 1
                assert (rank == 0) == (len(co) == 2)
                if len(co) == 2:
                    assert co == [a,b]
                    prime_b.add((p,a*b))
    assert prime_b == leaks
    b2 = sum(c*(1-r+r*(r-1)//2) for r,c in hist.items())
    b4 = b2 + sum(c*r*(r-1)*(r-2)*(r-7)//24 for r,c in hist.items())
    assert b2 >= b4 == len(leaks) and max(hist) <= 4
    # Count the unconditioned candidate pairs by their opposite axis.
    bound = min(isqrt(U//2),U//((y+1)*(y+1)))
    pairs = sum(bisect_right(bank,isqrt(U//p))-bisect_right(bank,y)
                for p in bank[bisect_right(bank,z):bisect_right(bank,bound)])
    return pure,diag,[hist[i] for i in range(5)],(pairs,len(key),len(leaks),b2,b4),key


def main():
    assert __debug__
    rec = read(HERE/'receipt_geode.json')
    survey = read(HERE.parent/'v3_36B_Legendre_Shield_Survey2_Lab'/'receipt_leg_shield_survey2.json')
    cases = 0
    for d in range(1,65):
        for offset in range(d):
            for width in range(d+1):
                x = d+offset
                assert window(x,x+width-1,d) == [j//d for j in range(x,x+width) if pulse(d,j)]
                cases += 1
    for s in rec['stage_checks']:
        W,z,y,U,r = (s[k] for k in ('W','z','y','U','sixth_root'))
        assert z*z*z <= U < (z+1)*(z+1)*(z+1)
        assert (z+1)*prod([y]*3) <= U < (z+1)*prod([y+1]*3)
        assert prod([r]*6) <= U < prod([r+1]*6)
        assert s['base'] <= y <= min(z,3*isqrt(W)) and s['source_boundary'] <= z
        assert s['width'] < s['stride_floor'] and U == (s['T']+s['h'])*W-1
    refs = survey['probe_2_2_p_profile_and_discrete_caps']
    bank = complete_bank(max(isqrt(a['U']) for a in refs))
    checks, seen = 0, []
    for row, src in zip(rec['profile_checks'], refs, strict=True):
        W,y,q,z = (row[k] for k in ('W','y','q','z'))
        assert W == src['W'] and y == src['head_labels']['y_cube_all']
        b = src['by_y'][str(y)]
        pin = b['transposed_verify_block']
        names = [next(k for k in pin if k.startswith(c)) for c in ('Cap1_', 'Cap2_', 'Cap3a_', 'Cap3b_', 'Cap3c_')]
        anchors = {pin['t']} | {row['maxima'][name]['t'] for name in names}
        for t in sorted(anchors):
            P,diagonal,hist,vals,key = direct(W,q,z,y,t,bank)
            checks += 1
            for name,value in zip(names,vals,strict=True):
                hi = row['maxima'][name]
                if hi['t'] == t:
                    rat = b['envelopes'][name]['max_Cap_over_blockPure']
                    assert value*rat['den'] == rat['num']*P and (value,P) == (hi['num'],hi['den'])
            if t == pin['t']:
                sample = row['sample']
                assert P == pin['blockPure'] and hist == sample['ranks_0_to_4'] and diagonal == sample['diagonal']
                assert vals == tuple(pin[k] for k in names)
                assert vals[2] == pin['shieldSpill'] == pin['omega2_from_transposed_ap_sum']
                v = sample['address']
                assert key[v['a'],v['p']] == v['b'] and v['u'] == v['a']*v['b']
                assert v['wave']*W+v['slot'] == v['x'] == v['p']*v['u']
                assert v['rem'] == (t+2)*W-1-v['x'] == v['U_rem_a']+v['a']*v['digit']
                seen.append(vals[2])
    assert seen == [20,85,730,9825]
    print(f'Independent direct factor reads PASS at {checks} distinct sample/maximum starts, '
          f'{cases} window cases, {len(rec["stage_checks"])} frozen heads, spills {seen}')


if __name__ == '__main__':
    main()
