"""Verify the small-conductor part of the uniform signed-count bound using physical roots."""
from bisect import bisect_right
from functools import cache
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt

from check_split_window import clear, sqrt_prime

STOP = 512
DENOMINATOR = 110


@cache
def prime_by_full_division(p):
    return p >= 3 and p % 2 == 1 and all(p % j for j in range(3, isqrt(p) + 1, 2))


def main():
    if not __debug__:
        raise RuntimeError("enable assertions to verify the witnesses")
    alphabet = []
    for n in range(2, 2 * (STOP - 1)**2 + 1):
        if clear(n, alphabet):
            alphabet.append(n)
    digest = sha256()
    total = 0
    highest_ratio = Fraction(0)
    farthest = None
    examples = []
    for d in range(3, STOP):
        y = d*d
        required = y // DENOMINATOR + 1
        count, previous = 0, y
        for index in range(bisect_right(alphabet, y), bisect_right(alphabet, 2*y)):
            p = alphabet[index]
            if pow(-d, (p-1)//2, p) != 1:
                continue
            r = sqrt_prime((-d) % p, p)
            # These are the acceptance conditions. The two generators can only
            # propose candidates; every counted row has its own checked evidence.
            assert y <= previous < p <= 2*y < d**6
            assert prime_by_full_division(p) and 0 < r < p and (r*r + d) % p == 0
            digest.update(f"{d},{p},{r}\n".encode("ascii"))
            previous = p
            count += 1
            if count == required:
                break
        assert DENOMINATOR * count > y and count == required
        total += count
        ratio = Fraction(previous, y)
        if ratio > highest_ratio:
            highest_ratio = ratio
            farthest = [d, previous]
        if d in (3, 4, 7, STOP - 1):
            examples.append([d, count, previous])
    print(json.dumps(dict(D_interval=[3, STOP - 1], denominator=DENOMINATOR,
                          checked_conductors=STOP-3, checked_roots=total,
                          witness_sha256=digest.hexdigest(), examples=examples,
                          largest_last_prime_over_D2=str(highest_ratio),
                          attained_at=farthest), indent=2))


if __name__ == "__main__":
    main()
