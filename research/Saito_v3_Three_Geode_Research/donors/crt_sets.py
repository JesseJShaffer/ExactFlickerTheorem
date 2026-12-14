"""Count V13 projected rail obstructions with clipped CRT sets and no address masks."""
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from math import gcd, isqrt, prod


def prime_basis(limit):
    """All primes up to the requested mathematical horizon."""
    if limit < 2:
        return ()
    root = isqrt(limit)
    small = bytearray([1]) * (root + 1)
    small[:2] = b'\0\0'
    for p in range(2, isqrt(root) + 1):
        if small[p]:
            small[p*p::p] = bytes((root-p*p)//p+1)
    seeds = [p for p in range(2, root+1) if small[p]]
    primes = []
    for a in range(2, limit+1, 32768):
        b = min(limit, a+32767)
        block = bytearray([1]) * (b-a+1)
        for p in seeds:
            begin = max(p*p, a + (-a) % p)
            if begin <= b:
                block[begin-a::p] = bytes((b-begin)//p+1)
        primes.extend(a+i for i, prime in enumerate(block) if prime)
    return tuple(primes)


def is_prime(n):
    if n < 2 or (n % 2 == 0 and n != 2):
        return False
    return all(n % d for d in range(3, isqrt(n)+1, 2))


def next_owners(M, count):
    if M < 2 or count < 1:
        raise ValueError("Expected M >= 2 and at least one upper owner.")
    n = isqrt(M-1)
    owners = []
    while len(owners) < count:
        n += 1
        if is_prime(n):
            owners.append(n)
    return owners


@dataclass
class Stats:
    complete_periods_folded: int = 0
    cardinality_nodes: int = 0
    empty_after_wheel: int = 0
    singleton_after_wheel: int = 0
    floor_total_with_no_remaining_heads: int = 0


@dataclass(frozen=True)
class Progression:
    first: int
    stride: int
    last: int

    def restrict(self, p, residue):
        """Intersection with a prime-modulus residue, retaining the original clip."""
        if self.stride % p == 0:
            return self if self.first % p == residue else None
        shift = (residue-self.first) * pow(self.stride % p, -1, p) % p
        first = self.first + self.stride*shift
        if first > self.last:
            return None
        return Progression(first, self.stride*p, self.last)


class Wheel:
    """Only a bounded prefix of the owner's constraints is expanded."""
    def __init__(self, heads):
        mod, allowed = 1, [0]
        for p, forbidden in heads:
            allowed = [r+mod*k for r in allowed for k in range(p)
                       if (r+mod*k) % p not in forbidden]
            mod *= p
        self.period, self.allowed = mod, allowed
        self.index = {}

    def count_and_singleton(self, ap):
        """Count wheel-clear values in an arbitrary AP, selecting one iff unique."""
        if not self.allowed or ap.first > ap.last:
            return 0, None
        g = gcd(ap.stride, self.period)
        period = self.period//g
        r = ap.first % g
        step = (ap.stride//g) % period
        key = (g, r, step)
        if key not in self.index:
            inv = pow(step, -1, period) if period > 1 else 0
            allowed = sorted(((a-r)//g*inv) % period for a in self.allowed if a % g == r)
            self.index[key] = inv, allowed
        inv, allowed = self.index[key]
        if not allowed:
            return 0, None
        a = ((ap.first-r)//g * inv) % period
        b = a + (ap.last-ap.first)//ap.stride
        whole, pos = divmod(b,period)
        start = bisect_left(allowed,a)
        count = whole*len(allowed) + bisect_right(allowed,pos) - start
        if count != 1:
            return count, None
        i = allowed[start] if start < len(allowed) else period+allowed[0]
        return 1, ap.first+ap.stride*(i-a)


class ClearSet:
    """Intersection of complements of locally forbidden residue fibers."""
    def __init__(self, heads, stats):
        self.stats = stats
        self.heads = tuple(heads)
        self.combined_period = prod(p for p, _ in heads)
        self.complete_mass = prod(p-len(fs) for p, fs in heads)
        self.wheel = Wheel([(p, fs) for p, fs in heads if p <= 7])
        self.residual = tuple((p, fs) for p, fs in heads if p > 7)
        self.empty = any(len(fs) == p for p, fs in heads)

    def cardinality(self, ap):
        if ap is None or ap.first > ap.last or self.empty:
            return 0
        length = 1 + (ap.last-ap.first)//ap.stride
        if ap.stride == 1 or gcd(self.combined_period, ap.stride) == 1:
            period, mass = self.combined_period, self.complete_mass
        else:
            period, mass = 1, 1
            for p, fs in self.heads:
                if ap.stride % p == 0:
                    if ap.first % p in fs:
                        return 0
                else:
                    period *= p
                    mass *= p-len(fs)
        cycles, remainder = divmod(length,period)
        self.stats.complete_periods_folded += cycles
        if remainder == 0:
            return cycles*mass
        tail = Progression(ap.first+ap.stride*cycles*period, ap.stride, ap.last)
        return cycles*mass + self._cardinality(tail,len(self.residual))

    def _cardinality(self, ap, depth):
        self.stats.cardinality_nodes += 1
        n, single = self.wheel.count_and_singleton(ap)
        if n == 0:
            self.stats.empty_after_wheel += 1
            return 0
        if depth == 0:
            self.stats.floor_total_with_no_remaining_heads += 1
            return n
        if n == 1:
            self.stats.singleton_after_wheel += 1
            return int(all(single % p not in forbidden
                           for p, forbidden in self.residual[:depth]))
        for i in range(depth):
            p, forbidden = self.residual[i]
            for residue in forbidden:
                child = ap.restrict(p, residue)
                if child is not None:
                    n -= self._cardinality(child, i)
            if n == 0:
                break
        return n


def reflected_clock(intercept, step, p):
    """Return the class for p | intercept-step*k; (1,0) is the whole axis."""
    if step % p == 0:
        return (1, 0) if intercept % p == 0 else None
    return p, (intercept * pow(step % p, -1, p)) % p


