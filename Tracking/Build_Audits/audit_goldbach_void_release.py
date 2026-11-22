"""Replay prospective owner budgets on full square shells and signed donor clips."""

from collections import Counter
from math import gcd, isqrt

from audit_goldbach_signed_track_regression import prime_interval


def cube_floor(n):
    low, high = 0, 1
    while high**3 <= n:
        high *= 2
    while high-low > 1:
        mid = (low+high)//2
        if mid**3 <= n:
            low = mid
        else:
            high = mid
    return low


class Shell:
    def __init__(self, s, primes):
        self.s = s
        self.low, self.high = s*s+1, (s+1)**2-1
        self.z = cube_floor(self.high)
        self.bank = set(range(self.low, self.high+1))
        self.rough = self.bank.copy()
        self.slots = {}
        self.closures = {}
        self.donors = [p for p in primes if p <= 2*s+12]
        owners = [p for p in primes if p <= s]
        for q in owners:
            first = ((self.low+q-1)//q)*q
            if q <= self.z:
                self.rough.difference_update(range(first, self.high+1, q))
                continue
            self.closures[q] = self.rough.intersection(range(first, self.high+1, q))
            self.slots[q] = {q*r for r in range(max(s+1, first//q), self.high//q+1)
                             if gcd(r, 210) == 1}
            assert self.closures[q] <= self.slots[q]
        # Independent square-root sieve is used solely to audit the terminal ledger.
        prime = prime_interval(self.low, self.high)
        self.actual = {n for n in self.bank if prime(n)}
        blocked = set().union(*self.closures.values())
        assert self.actual == self.rough-blocked
        assert len(blocked) == sum(map(len, self.closures.values()))

    def measure(self, clip, extra=(11, 13, 17, 19, 23)):
        supply = len(self.rough & clip)
        actual = len(self.actual & clip)
        full_budget = sum(map(len, self.slots.values()))
        rows = [(q, positions & clip) for q, positions in self.slots.items()]
        initial = supply-sum(len(positions) for _, positions in rows)
        exact, advance = initial, initial
        early, predicted = (0 if initial > 0 else None), (0 if initial > 0 else None)
        for i, (q, positions) in enumerate(rows, 1):
            loss = len(self.closures[q] & clip)
            # These cofactors are known to be composite before any upper prime label is read.
            marked = sum(any((n//q) % p == 0 for p in extra) for n in positions)
            assert all(p <= self.s for p in extra)
            assert 0 <= marked <= len(positions)-loss
            exact += len(positions)-loss
            advance += marked
            if early is None and exact > 0:
                early = i
            if predicted is None and advance > 0:
                predicted = i
        assert advance <= exact == actual
        return supply, supply-full_budget, initial, early, predicted, advance, actual


def main():
    sample = (33, 177, 316, 608, 1000, 3000, 5000, 6715, 6900, 9489,
              10000, 10475, 15000, 20000, 50000, 100000)
    prime = prime_interval(0, 2*max(sample)+12)
    primes = [n for n in range(2, 2*max(sample)+13) if prime(n)]
    totals = {mode: Counter() for mode in ('sum', 'difference', 'either')}
    for s in sample:
        shell = Shell(s, primes)
        full = shell.measure(shell.bank)
        if s == 10_475:
            assert full == (1863, -101, -101, 16, 39, 461, 1090)
        print('whole shell S, supply, initial, exact stages, predicted stages, marked floor, final',
              s, full[0], *full[2:])
        for shift in range(0, 12, 2):
            even = s*(s+1)+shift
            arms = {mode: {even+sign*p for p in shell.donors if even+sign*p in shell.bank}
                    for mode, sign in (('sum', -1), ('difference', 1))}
            assert not arms['sum'] & arms['difference']
            arms['either'] = arms['sum'] | arms['difference']
            for mode, arm in arms.items():
                supply, uncut, start, first, predicted, floor, wins = shell.measure(arm)
                row = totals[mode]
                row['targets'] += 1
                row['raw full-wheel cap succeeds'] += uncut > 0
                row['clipped cap succeeds initially'] += start > 0
                row['marked lower bound succeeds'] += predicted is not None
                row['actual strict stage'] += first is not None
                if s == 6_715 and shift == 0 and mode == 'sum':
                    assert (supply, uncut, start, floor, wins) == (149, -1110, 2, 40, 92)
                if s == 100_000 and shift == 0 and mode == 'sum':
                    assert (supply, start, floor, wins) == (1366, -194, 145, 790)
                if shift == 0 and s in (6715, 10475, 100000):
                    print('target, branch, supply, uncut, clipped, first, predicted, marked floor, final',
                          even, mode, supply, uncut, start, first, predicted, floor, wins)
    for mode, result in totals.items():
        assert result['targets'] == result['marked lower bound succeeds'] == 96
        print('six rails across all sample shells', mode, dict(result))


if __name__ == '__main__':
    main()
