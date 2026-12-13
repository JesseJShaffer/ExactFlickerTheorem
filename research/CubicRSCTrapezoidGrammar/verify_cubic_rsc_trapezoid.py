"""Paired finite replay. The pulse pass finishes before the independent factor audit."""
from collections import Counter, defaultdict
from hashlib import sha256
from math import isqrt
import json
import sys

from pathlib import Path


def pulse(p, m):
    """#016 bPulse p 0 m on positive arguments."""
    assert m > 0
    return m // p - (m - 1) // p


def bank_to(z):
    """#171 extendBankLead, always ending the next step at or below the square limit."""
    assert z >= 2
    head, bank = 2, [2]
    while head < z:
        stop = min(head * head, z)
        new = [a for a in range(head + 1, stop + 1)
               if all(p * p > a or not pulse(p, a) for p in bank)]
        bank.extend(new)
        head = stop
    return bank


def cube_head(U):
    lo, hi = 0, U + 1
    while lo + 1 < hi:
        c = (lo + hi) // 2
        if c * c * c <= U:
            lo = c
        else:
            hi = c
    assert lo * lo * lo <= U < hi * hi * hi
    return lo


def addressed(n, W, d, u):
    x = d * u
    M, y = (d + u) // 2, (u - d) // 2
    delta = M - n
    t, r = divmod(x, W)
    quotient, rem = divmod(x, d)
    assert (quotient, rem) == (u, 0) and t * W + r == d * quotient + rem
    assert M - y == d and M + y == u and M * M == x + y * y
    assert (u < 2 * d) == (3 * y < M) and (u == 2 * d) == (3 * y == M)
    assert 2 * n * (delta - 1) + delta * delta <= y * y < 2 * n * delta + delta * delta
    return dict(W=W, t_wave=t, r_slot=r, address=x, divisor=d, u_cof=u, rem=rem,
                delta_lift=delta, M=M, y=y)


def radial_pass(n, W, z, bank, wheel):
    """tail_lift_cap and radial_tail_window. Place by lift first, independently of column division."""
    U = n * n + 2 * n
    h = z + 1
    end = max(0, (U + h * h) // (2 * h) - n)
    off, on = {}, {}
    for delta in range(1, end + 1):
        M = n + delta
        hi = 2 * n * delta + delta * delta
        start = isqrt(hi - 2 * n - 1) + 1
        stop = min(isqrt(hi - 1), M - h)
        for y in range(start, stop + 1):
            d, u = M - y, M + y
            if any(pulse(p, d) or pulse(p, u) for p in wheel):
                continue
            row = addressed(n, W, d, u)
            assert row["delta_lift"] == delta and row["y"] == y
            off[delta, y] = row
            # Same bank, independent two-residue read attached to a full quotient witness.
            if all(y % p != M % p and (y + M) % p != 0 for p in bank):
                on[delta, y] = row
    return end, off, on


def illuminate(n):
    L, U = n * n, n * n + 2 * n
    z = cube_head(U)
    bank = bank_to(z)
    W, wheel = 1, []
    for p in bank:
        if W * p > n:
            break
        W *= p
        wheel.append(p)
    assert W >= 2 and W <= n < W * (bank[len(wheel)] if len(wheel) < len(bank) else z + 1)

    def clear(x, mask):
        return all(not pulse(p, x) for p in mask)

    S = {x for x in range(L + 1, U + 1) if clear(x, wheel)}
    one = {x for x in S if clear(x, bank)}
    full, off, on = {}, {}, {}
    # Transpose the physical band along d. d is an integer coordinate, never a prime test.
    for d in range(3, n + 1, 2):
        if not clear(d, wheel):
            continue
        for u in range(L // d + 1, U // d + 1):
            if not clear(u, wheel):
                continue
            row = addressed(n, W, d, u)
            M, y = row["M"], row["y"]
            cell = (row["delta_lift"], y)
            assert cell not in full and d < u and row["address"] in S
            assert 2 * sum(range(y, M)) + d == row["address"]
            full[cell] = row
            if d > z:
                off[cell] = row
                if all(not pulse(p, M - y) and not pulse(p, M + y) for p in bank):
                    on[cell] = row
    end, radial_off, radial_on = radial_pass(n, W, z, bank, wheel)
    assert radial_off == off and radial_on == on
    targets = {r["address"] for r in radial_on.values()}
    assert targets <= one and len(on) == len(targets)
    return W, z, bank, S, full, off, on, one, one - targets, end


def reread(x, pairs):
    """#024/#026. Ordered proper divisors peel entire exponents, then a terminal quotient."""
    rem, R, S, C, k, j, ell, shared, B, tau = x, 1, 1, 1, 0, 0, 0, 0, 0, 1
    sources = []
    for d, _ in pairs:
        e = 0
        while pulse(d, rem):
            rem //= d
            e += 1
        if e:
            sources.append((d, e))
    if rem > 1:
        sources.append((rem, 1))
    for p, e in sources:
        cube = min(e % 2, e // 2)
        linear, square = e % 2 - cube, e // 2 - cube
        assert e == linear + 2 * square + 3 * cube
        if linear:
            R *= p
        for _ in range(square):
            S *= p
        if cube:
            C *= p
        k += linear
        j += int(square > 0)
        ell += cube
        shared += int(square > 0) * cube
        B += square
        tau *= 1 + e
    c3 = C * C * C
    assert c3 + c3 * (S * S - 1) + S * S * c3 * (R - 1) == R * S * S * c3 == x
    assert k + j + ell - shared == len(sources)
    assert k + 2 * B + 3 * ell == sum(e for _, e in sources)
    assert tau == 2 * (1 + len(pairs))
    label = f"P-{k}" if not j and not ell else f"k{k}_j{j}_c{ell}_s{shared}_B{B}"
    return label, sources


def band_check(n):
    cols, odds, widths = Counter(), Counter(), []
    L, U = n * n, n * n + 2 * n
    example = None
    for delta in range(1, isqrt(n) // 2 + 1):
        hi = 2 * n * delta + delta * delta
        lo = hi - 2 * n
        a, b = isqrt(lo - 1) + 1, isqrt(hi - 1)
        assert (a - 1) * (a - 1) < lo <= a * a
        assert b * b < hi <= (b + 1) * (b + 1)
        assert n < (max(0, b - a) + 2) * (b + 1)
        assert isqrt(isqrt(n)) <= max(0, b - a) + 3
        widths.append(b - a + 1)
        for y in range(a, b + 1):
            p = n + delta - y
            u = n + delta + y
            bottom, top = L // p + 1, U // p
            assert n < 2 * p and bottom <= u <= top
            count = sum(i % 2 for i in range(bottom, top + 1))
            assert count <= 2
            cols[top - bottom + 1] += 1
            odds[count] += 1
            if n == 10000 and p == 9689 and delta == 5:
                example = dict(p=p, u=u, delta=delta, y=y, column=list(range(bottom, top + 1)))
    return dict(widths_inclusive=widths, unrestricted_slots=cols, odd_slots=odds, example=example)


def check(n):
    W, z, bank, S, full, off, on, one, lit, end = illuminate(n)
    L, U = n * n, n * n + 2 * n
    # Independent square-horizon control after illumination, including even addresses.
    splits = defaultdict(list)
    for a in range(2, n + 1):
        for b in range(L // a + 1, U // a + 1):
            assert a < b
            splits[a * b].append((a, b))
    primes = set(range(L + 1, U + 1)) - splits.keys()
    assert lit == primes and primes <= S
    assert S == {x for x in range(L + 1, U + 1) if all(W % a for a, _ in splits[x])}
    assert {(r["divisor"], r["u_cof"]) for r in full.values()} == {t for x in S for t in splits[x]}
    labels, cubes, p2t = Counter(), [], set()
    for x in sorted(S):
        label, rows = reread(x, splits[x])
        labels[label] += 1
        pure_cube = len(rows) == 1 and rows[0][1] == 3
        assert (len(splits[x]) == 1) == (label == "P-2" or pure_cube)
        if pure_cube:
            cubes.append(addressed(n, W, *splits[x][0]))
        if label == "P-2" and rows[0][0] > z:
            p2t.add(x)
        if len(splits[x]) > 1:
            assert rows[0][0] <= z
    assert len(cubes) <= 1 and {r["address"] for r in on.values()} == p2t
    assert one == lit | p2t
    assert len(primes) + len(full) == len(S) + sum(max(0, len(splits[x])-1) for x in S)

    def counts(table):
        uniq = len({r["address"] for r in table.values()})
        return dict(hits=len(table), unique=uniq, excess=len(table)-uniq)

    return dict(N=n, W=W, z=z, delta_cap=end, last_prime=bank[-1], bank_card=len(bank), unit=len(S),
                all_pairs=counts(full), EFT_OFF=counts(off), EFT_ON=counts(on), P2t=len(p2t),
                pulse1=len(one), lit=len(lit), fp=len(lit-primes), fn=len(primes-lit),
                lit_hash=sha256(str(sorted(lit)).encode()).hexdigest(), sample=next(iter(on.values()), None),
                species=labels, cubes=cubes, tip=band_check(n))


def main():
    assert __debug__
    cases = {n: check(n) for n in [*range(2, 65), 100, 210, 1000, 2310, 10000]}
    top = cases[10000]
    assert (top["W"], top["z"], top["lit"], top["P2t"]) == (2310, 464, 1081, 728)
    assert top["EFT_OFF"] == dict(hits=2596, unique=1845, excess=751)
    assert top["EFT_ON"] == dict(hits=728, unique=728, excess=0)
    for n, target in [(11, 125), (18, 343)]:
        assert [r["address"] for r in cases[n]["cubes"]] == [target]
    summary = dict(all_checks_ok=True, native_operator_receipts={
        "shell_prime_trapezoid_conservation": len(cases),
        "pulse1_sdiff_pulse2_eq_primes": sum(row["lit"] for row in cases.values()),
        "radial_tail_window": sum(row["EFT_OFF"]["hits"] for row in cases.values()),
        "placed_slice": sum(row["all_pairs"]["hits"] for row in cases.values()),
        "indexed_packet_read": sum(row["unit"] for row in cases.values()),
        "yBand_width_cross_mul_lower": sum(len(row["tip"]["widths_inclusive"]) for row in cases.values())
    }, controls="Full proper-pair transposition through N, followed by ordered exponent peeling.",
       shells_checked=list(cases), cases=[cases[i] for i in [11, 18, 30, 210, 1000, 2310, 10000]])
    output = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("receipt_cubic_rsc.json")
    output.write_text(json.dumps(summary, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
