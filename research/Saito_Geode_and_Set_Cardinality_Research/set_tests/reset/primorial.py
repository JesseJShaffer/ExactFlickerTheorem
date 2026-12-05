"""Exact N-driven distributed reset and its complete-period set cardinalities."""
from argparse import ArgumentParser
from fractions import Fraction
from math import gcd, prod


def prime_stream():
    def is_prime(n, basis):
        for p in basis:
            if p * p > n:
                break
            if n % p == 0:
                return False
        return True

    primes = []
    candidate = 2
    while True:
        if is_prime(candidate, primes):
            primes.append(candidate)
            yield candidate
        candidate = 3 if candidate == 2 else candidate + 2


def exp_below_integer(x, k):
    """Exact comparison exp(x) < k for integer x>0 by rational series bounds."""
    term = value = Fraction(1)
    n = 0
    while value < k:
        n += 1
        term = term * x / n
        value += term
        if n + 2 > x:
            upper = value + term * x / (n + 1) / (1 - Fraction(x, n + 2))
            if upper <= k:
                return True
    return False


def group_count(k):
    count = 1
    while exp_below_integer((count + 1)**2, k):
        count += 1
    return count


class Reset:
    def __init__(self, primes, count):
        if not primes or not 1 <= count <= len(primes):
            raise ValueError("A reset requires a nonempty prime head and nonempty groups")
        self.primes = tuple(primes)
        self.period = prod(primes)
        self.totient = prod(p - 1 for p in primes)
        self.groups = [1] * count
        self.group_totients = [1] * count
        for p in primes:
            i = min(range(count), key=self.groups.__getitem__)
            self.groups[i] *= p
            self.group_totients[i] *= p - 1
        self.jumps = {1: Fraction(1)}
        self.jumps.update((g, Fraction(-phi, count)) for g, phi in zip(self.groups, self.group_totients))

    def jump(self, j):
        return self.jumps.get(gcd(j, self.period), Fraction(0))

    def period_class_counts(self):
        # Dividing by g bijects gcd(j,W)=g with the units of W/g.
        return {1: self.totient, **{g: self.totient // h for g, h in zip(self.groups, self.group_totients)}}


def schedule(n, exponent=500):
    if n < 1 or exponent < 1:
        raise ValueError("Supply positive N and conductor exponent")
    head, period = [], 1
    for candidate in prime_stream():
        if (period * candidate)**exponent > n:
            return (Reset(head, group_count(len(head))) if head else None), candidate
        head.append(candidate)
        period *= candidate


def describe(n, exponent):
    bank, next_prime = schedule(n, exponent)
    if bank is None:
        return {"head_size":0, "period":1, "first_excluded_prime":next_prime, "status":"empty head"}
    sizes = bank.period_class_counts()
    centered = sum(bank.jumps[g]*size for g, size in sizes.items())
    if centered != 0:
        raise ArithmeticError("Reset fails full-period centering")
    return {"head_size":len(bank.primes), "highest_included_prime":bank.primes[-1],
            "first_excluded_prime":next_prime, "period":bank.period, "groups":bank.groups,
            "full_period_signed_mass":str(centered),
            "class_counts":{str(g):n for g,n in sizes.items()}}


if __name__ == "__main__":
    import json
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int, help="Positive index; optionally raise it using --power")
    parser.add_argument("--power", type=int, default=1)
    parser.add_argument("--conductor-exponent", type=int, default=500)
    args = parser.parse_args()
    if args.power < 1:
        parser.error("--power must be positive")
    print(json.dumps(describe(args.N**args.power, args.conductor_exponent), indent=2))
