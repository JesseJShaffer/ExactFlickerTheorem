"""Build or independently verify (D, split prime, square root) for the finite base."""
import argparse
import csv
from math import isqrt
from pathlib import Path
import sys

STOP = 8192
RECEIPT = Path(__file__).with_name("split_window_base.csv")


def clear(n, alphabet):
    for p in alphabet:
        if p * p > n:
            break
        if n // p != (n - 1) // p:
            return False
    return True


def sqrt_prime(a, p):
    """Tonelli-Shanks for a nonzero quadratic residue at an odd prime."""
    odd = p - 1
    s = 0
    while odd % 2 == 0:
        s += 1
        odd //= 2
    root = pow(a, (odd + 1) // 2, p)
    t = pow(a, odd, p)
    if t != 1:
        z = 2
        while pow(z, (p - 1) // 2, p) == 1:
            z += 1
        c = pow(z, odd, p)
        while t != 1:
            i, v = 0, t
            while v != 1:
                v = v * v % p
                i += 1
            assert 0 < i < s
            b = pow(c, 1 << (s-i-1), p)
            root = root * b % p
            c = b * b % p
            t, s = t * c % p, i
    return min(root, p - root)


def generate():
    alphabet = []
    for n in range(2, isqrt(2 * STOP**2) + 1):
        if clear(n, alphabet):
            alphabet.append(n)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("D", "p", "r"))
    for d in range(3, STOP):
        for p in range((d*d + 1) | 1, 2*d*d + 1, 2):
            if clear(p, alphabet) and pow(-d, (p-1)//2, p) == 1:
                root = sqrt_prime((-d) % p, p)
                assert 0 < root < p and (root*root + d) % p == 0
                writer.writerow((d, p, root))
                break
        else:
            raise ArithmeticError(f"missing split prime for {d}")


def verify(path):
    # No generator, modular square-root routine or precomputed prime list is used.
    with path.open() as f:
        rows = csv.reader(f)
        assert next(rows) == ["D", "p", "r"]
        count = 0
        for expected, row in zip(range(3, STOP), rows, strict=True):
            d, p, r = map(int, row)
            assert d == expected and d*d < p <= 2*d*d < d**6
            assert p % 2 and all(p % a for a in range(3, isqrt(p) + 1, 2))
            assert 0 < r < p and (r*r + d) % p == 0
            count += 1
    print(f"{count} consecutive D verified independently")


def check_ledger(d, signs):
    """Read the three species physically and replay C by its clipped divisor rows."""
    z, x = d**2, d**6 - 1
    alphabet = []
    for n in range(2, isqrt(x) + 1):
        if clear(n, alphabet):
            alphabet.append(n)
    small = [p for p in alphabet if p <= z]
    a = b = primes = pairs = squares = 0
    for n in range(z+1, x+1):
        if any(n % p == 0 for p in small):
            continue
        owner = next((p for p in alphabet if p*p <= n and n % p == 0), n)
        sign = signs[n % d]
        if owner == n:
            primes += 1
            a += sign
        elif owner*owner == n:
            assert sign == 1
            squares += 1
        else:
            assert owner < n//owner and clear(n//owner, alphabet)
            pairs += 1
            b += sign
    prefix = [0]
    for n in range(1, d+1):
        prefix.append(prefix[-1] + signs[n % d])
    assert prefix[-1] == 0
    rows = [(1, 1)]
    for p in small:
        rows += [(k*p, -w*signs[p % d]) for k, w in rows if k*p <= x and w]
    full = sum(w * prefix[(x//k) % d] for k, w in rows)
    assert full - 1 - squares == a + b
    tail = sum(w * prefix[(x//k) % d] for k, w in rows if k >= d**5)
    transposed = sum(signs[n % d] * sum(w for k,w in rows if d**5 <= k <= x//n)
                     for n in range(1, d))
    assert tail == transposed and primes + a + pairs - b >= 2
    print(f"D={d} P={primes} Q={pairs} SQ={squares} A={a} B={b} C={a+b} tail={tail}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--generate", action="store_true")
    modes.add_argument("--ledger", action="store_true")
    args = parser.parse_args()
    if args.generate:
        generate()
    elif args.ledger:
        for discriminant, signs in [(3, (0, 1, -1)), (4, (0, 1, 0, -1)),
                                    (7, (0, 1, 1, -1, 1, -1, -1))]:
            check_ledger(discriminant, signs)
    else:
        verify(RECEIPT)
