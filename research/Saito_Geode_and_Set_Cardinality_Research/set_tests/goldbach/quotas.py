"""Count V13 projected rail obstructions with clipped CRT sets and no address masks."""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from dataclasses import asdict, dataclass
import json
from math import gcd, isqrt, prod
from pathlib import Path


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


def cubert(n):
    lo, hi = 0, 1 << ((n.bit_length()+2)//3)
    while lo < hi:
        mid = (lo+hi+1)//2
        if mid*mid*mid <= n:
            lo = mid
        else:
            hi = mid-1
    return lo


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


def rough_pair(E, step, primes, upper_head, lower_head, stats):
    heads = []
    for p in primes:
        if p > max(upper_head, lower_head):
            break
        residues = {0} if p <= upper_head else set()
        if p <= lower_head:
            clock = reflected_clock(E,step,p)
            if clock == (1,0):
                # A modulus-2 empty local wheel encodes the identically empty set.
                return ClearSet([(2, (0,1))], stats)
            if clock:
                residues.add(clock[1])
        if residues:
            heads.append((p,tuple(sorted(residues))))
    return ClearSet(heads,stats)


def counts_on_axis(a,b,E,step,primes,upper_head,lower_head,stats):
    if a > b:
        return 0,0,0
    interval = Progression(a,1,b)
    low = rough_pair(E,step,primes,upper_head,3,stats)
    rough = rough_pair(E,step,primes,upper_head,lower_head,stats)
    cofactor_heads = primes[:bisect_right(primes,upper_head)]
    seeds = 0
    for p in primes:
        if p > lower_head:
            break
        if p < 5:
            continue
        k, residue = divmod(E-p,step)
        if residue == 0 and a <= k <= b:
            seeds += int(all(k % t for t in cofactor_heads))
    small = low.cardinality(interval) - rough.cardinality(interval) - seeds
    large = 0
    for p in primes[bisect_right(primes, lower_head):]:
        stop = min(b,(E-p*p)//step)
        if stop < a:
            break
        clock = reflected_clock(E,step,p)
        if clock is not None:
            m, residue = clock
            first = a + (residue-a) % m
            large += rough.cardinality(Progression(first,m,stop))
    return small,large,seeds


def evaluate(M, ell):
    if M < 2 or ell <= isqrt(M-1) or not is_prime(ell):
        raise ValueError("The row requires prime ell > floor(sqrt(M-1)) and M >= 2.")
    E = 2*M
    a,b = max(ell, M//ell+1), (E-3)//ell
    stats = Stats()
    if b < a:
        return {'M':M, 'ell':ell, 'interval':[a,b], 'counts':[0,0,0,0],
                'quota':0,'seeds':0,'debits':[],'stats':asdict(stats)}
    u, y = cubert(b), max(3,cubert(M-1))
    assert a > u
    primes = prime_basis(max(isqrt(M-1),isqrt(b),3))
    small,large,seeds = counts_on_axis(a,b,E,ell,primes,u,y,stats)
    debits = []
    for r in primes:
        if r > isqrt(b):
            break
        if r <= u:
            continue
        start,stop = max(r,(a+r-1)//r), b//r
        xs,xl,_ = counts_on_axis(start,stop,E,ell*r,primes,u,y,stats)
        debits.append([r,xs,xl])
    ds,dl = sum(v[1] for v in debits), sum(v[2] for v in debits)
    return {'M':M, 'ell':ell, 'interval':[a,b], 'counts':[small,large,ds,dl],
            'quota':small+large-ds-dl, 'seeds':seeds, 'debits':debits,
            'stats':asdict(stats)}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--midpoint',type=int,action='append',required=True)
    parser.add_argument('--owners',type=int,default=3,help='number of successive prime rows')
    parser.add_argument('--output',type=Path)
    opts=parser.parse_args()
    rows=[evaluate(M,ell) for M in opts.midpoint for ell in next_owners(M,opts.owners)]
    out={'rows':rows,'totals':[sum(r['counts'][i] for r in rows) for i in range(4)],
         'quota':sum(r['quota'] for r in rows)}
    encoded=json.dumps(out,indent=2)+'\n'
    if opts.output:
        opts.output.write_text(encoded)
    else:
        print(encoded,end='')


if __name__=='__main__':
    main()
