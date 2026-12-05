"""Newtonian threshold atoms, positive K-orial radices, and oriented Cardano offset witnesses."""
import json
from math import factorial, prod

from check_margin import division, factorial_anchor, prime_sources


def rung(base, exponent):
    if exponent == 0:
        return 1
    half = 0
    for _ in range(1, exponent):
        half = sum(range(half, half + base))
    return half + half + base


def korial(start, length):
    return prod(range(start, start + length))


def falling_row(e):
    row = [1]
    for _ in range(e):
        row = [0] + [row[j - 1] + j * (row[j] if j < len(row) else 0) for j in range(1, len(row) + 1)]
    return row


def centered_row(r):
    row = [1]
    for _ in range(r):
        row = [1] + [row[j - 1] + (j+1)*(j+1) * (row[j] if j < len(row) else 0)
                     for j in range(1, len(row) + 1)]
    return row


def atom(x, base, anchor):
    total, level, threshold = 0, 1, base
    while threshold <= x:
        assert threshold == rung(base, level)
        end, _ = division(x, threshold, anchor)
        start, _ = division(x - 1, threshold, anchor)
        total += end - start
        threshold += sum(threshold for _ in range(base - 1))
        level += 1
    return total


def factor_depth(x, base):
    depth = 0
    while x // base * base == x:
        depth += 1
        x //= base
    return depth


def signed_band(low, high):
    if low > high:
        return -2 * sum(range(high + 1, low))
    return 2 * sum(range(low, high + 1))


def state(x, b, c, d):
    square = rung(abs(x), 2)
    cube = rung(abs(x), 3)
    return [(-cube if x < 0 else cube) + b*square + c*x + d,
            3*square + (3+2*b)*x + 1+b+c, 6*x+6+2*b]


def step(registers, direction):
    value, first, second = registers
    if direction == 1:
        return [value + first, first + second, second + 6]
    previous_second = second - 6
    previous_first = first - previous_second
    return [value - previous_first, previous_first, previous_second]


def verify_band(x, b, c, d, value):
    half = x * (x - 1) // 2
    if (c-b) % 2:
        shift = (c-b+1) // 2
        lhs = signed_band(half+shift, half+shift+x+b-1)
        rhs = b*c-d
    else:
        shift = (c-b) // 2
        lhs = signed_band(half+shift, half+shift+x+b-1) + x
        rhs = b*(c-1)-d
    assert lhs - rhs == value
    return lhs, rhs


def main():
    if not __debug__:
        raise RuntimeError('Receipt generation requires Python assertions.')
    operators = {}
    operators['Stirling_korial_reconstructions'] = 0
    for b in (1, 2, 3, 5, 10, 30):
        for e in range(13):
            terms = [c * korial(max(0, b+1-j), j) for j, c in enumerate(falling_row(e))]
            assert sum(terms) == rung(b, e)
            assert all(korial(max(0, b+1-j), j) % factorial(j) == 0 for j in range(e+1))
            operators['Stirling_korial_reconstructions'] += 1
    operators['centered_MUR_korial_reconstructions'] = 0
    for m in range(1, 13):
        for r in range(9):
            assert rung(m, 2*r+1) == sum(w*korial(max(0, m-j), 2*j+1) for j,w in enumerate(centered_row(r)))
            operators['centered_MUR_korial_reconstructions'] += 1
    wrong = sum(c*korial(max(0, 2-j)+1, j) for j,c in enumerate(falling_row(3)))
    assert wrong == 14 and rung(2,3) == 8
    ladders = []
    for b in (2, 3, 10):
        ladder = [1]
        while ladder[-1] <= 4999:
            ladder.append(rung(b, len(ladder)))
        ladders.append(ladder)
    factorials = [1]
    while factorials[-1] <= 4999:
        factorials.append(factorials[-1]*(len(factorials)+1))
    ladders.append(factorials)
    operators['joint_FLog_radix_brackets'] = 0
    for n in range(1,5000):
        cells = [next((l,u) for l,u in zip(z,z[1:]) if l <= n < u) for z in ladders]
        assert max(l for l,_ in cells) <= n < min(u for _,u in cells)
        assert all(l < u for l,_ in cells for _,u in cells)
        operators['joint_FLog_radix_brackets'] += 1
    operators['aligned_signed_offset_pulses'] = 0
    anchors = (rung(2,9), rung(3,6), rung(10,3), 3*rung(10,2), korial(7,5), factorial(6))
    for w in anchors:
        for p in (2,3,5,7):
            for k in range(1,factor_depth(w,p)+1):
                divisor = rung(p,k)
                for delta in range(-65,66):
                    anchor = factorial_anchor(w+65)
                    assert division(w+delta,divisor,anchor)[1] == division(delta,divisor,anchor)[1]
                    operators['aligned_signed_offset_pulses'] += 1
    operators['all_threshold_atom_rows'] = 0
    for x in range(1, 1001):
        a = factorial_anchor(x)
        depths = {b: atom(x, b, a) for b in (2, 3, 5, 10)}
        assert all(d == factor_depth(x,b) for b,d in depths.items())
        assert depths[10] == min(depths[2], depths[5])
        operators['all_threshold_atom_rows'] += len(depths)
    for p in (2,3,5,7):
        for a in (1,7,31):
            for length in range(12):
                assert factor_depth(korial(a,length),p) == sum(atom(n,p,factorial_anchor(n)) for n in range(a,a+length))
    operators['Korial_valuation_segments'] = 4*3*12
    operators['oriented_Cardano_band_offsets'] = 0
    for roots in ((1,23,25),(2,3,5),(2,2,5),(3,3,3),(1,5,8)):
        u,v,w = roots
        b,c,d = -(u+v+w), u*v+u*w+v*w, -u*v*w
        for a in (rung(2, 4), rung(3, 3), rung(10, 1), korial(3, 3)):
            for inc in (-1,1):
                registers = state(a,b,c,d)
                for distance in range(36):
                    x = a + inc*distance
                    value = registers[0]
                    assert value == (x-u)*(x-v)*(x-w) and (value == 0) == (x in roots)
                    verify_band(x,b,c,d,value)
                    operators['oriented_Cardano_band_offsets'] += 1
                    registers = step(registers,inc)
    registers = state(27,-49,623,-575)
    table = []
    for x in range(27,22,-1):
        table.append([x,registers[0]])
        verify_band(x,-49,623,-575,registers[0])
        registers = step(registers,-1)
    assert [v for x,v in table] == [208,75,0,-23,0]
    operators['square_shell_power_families'] = 0
    for m in range(1,101):
        n = 4*m
        lo,hi = n*n,n*(n+2)
        assert hi//4-lo//4 == 2*m and hi//8-lo//8 == m
        operators['square_shell_power_families'] += 1
    shell_prime = rung(2,9)+29
    assert 23*23 < shell_prime <= 23*25 and all(
        atom(shell_prime,p,factorial_anchor(shell_prime)) == 0 for p in prime_sources(23))
    operators['square_cutoff_sources_on_541'] = len(prime_sources(23))
    def shell_hits(n, threshold):
        lo,hi = n*n,n*(n+2)
        first,_ = division(lo,threshold,factorial_anchor(hi))
        last,_ = division(hi,threshold,factorial_anchor(hi))
        return [j*threshold for j in range(first+1,last+1)]
    print(json.dumps(dict(all_checks_ok=True, native_operator_receipts=operators,
                         RSC_575=dict(blocks=[23,25,1], cubic_coefficients=[1,-49,623,-575],
                                      anchor=27, signed_reverse_trace=table, band_at_25=verify_band(25,-49,623,-575,0)),
                         shell_23_prime_witness=dict(anchor=512, offset=29, address=shell_prime),
                         natural_subtraction_guard=dict(base=2,degree=3,wrong=wrong,correct=8),
                         shell_10=dict(square_multiples=shell_hits(10,rung(2,2)),cube_multiples=shell_hits(10,rung(2,3)))),
                     sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
