"""Predict clipped two-arm heads and tail losses before reading endpoint primes."""

from dataclasses import dataclass
from functools import cache
from fractions import Fraction
from math import gcd, isqrt

from audit_goldbach_signed_track_regression import prime_interval, trial_prime


FIRST = 223_093_292
TARGETS = 30_000


def as_mask(positions):
    answer = 0
    for i in positions:
        answer |= 1 << i
    return answer


def reverse_mask(mask, width):
    return int(format(mask, f'0{width}b')[::-1], 2)


@cache
def squares(p):
    return {x*x % p for x in range(p)}


def nonresidue_pair_phases(p, total):
    return {x for x in range(p) if x not in squares(p) and (total-x) % p not in squares(p)}


def check_fold_phases():
    cases = 0
    for p in range(3, 200, 2):
        if not trial_prime(p):
            continue
        minus = 1 if p-1 in squares(p) else -1
        for c in range(p):
            count = len(nonresidue_pair_phases(p, c))
            if c:
                char = 1 if c in squares(p) else -1
                assert 4*count == p-2+2*char-minus
            else:
                assert count == ((p-1)//2 if minus == 1 else 0)
            if p >= 13 and p % 4 == 1:
                assert count >= (p-5)//4
            cases += 1
    print(f'Jacobi counts: all {cases} target phases on odd primes through 199')
    partials = 0
    for p in (5, 13, 17):
        for c in range(p):
            phases = nonresidue_pair_phases(p, c)
            for stride in range(1, p):
                bank = {j for j in range(p) if (-stride*j) % p in phases}
                assert len(bank) == len(phases)
                for start in range(p):
                    count = 0
                    for length in range(2*p+1):
                        cycles, extra = divmod(length, p)
                        assert count >= cycles*len(bank)+max(0, extra+len(bank)-p)
                        count += (start+length) % p in bank
                        partials += 1
    for wave in (210, 420, 2310, 30030):
        p = 13
        for even_rail in range(0, 12, 2):
            target = FIRST+even_rail
            for b in (1, 7, 11, wave-1):
                u, v = 10562, 10563
                rows = {j for j in range(p) if (u*u-b-wave*j) % p not in squares(p)
                        and (v*v-target+b+wave*j) % p not in squares(p)}
                if gcd(p, wave) == 1:
                    assert len(rows) == len(nonresidue_pair_phases(p, (u*u+v*v-target) % p))
                else:
                    assert len(rows) in (0, p)
    print(f'clipped phase checks={partials}; frozen and fresh sources checked on four waves')


@dataclass
class Shell:
    s: int
    low: int
    high: int
    cap: int
    head: int
    loss: int
    owners: dict
    eligible: int

    @property
    def length(self):
        return self.high-self.low+1


@cache
def forecast_shell(s):
    low, high = s*s+1, (s+1)**2-1
    cap = s+1-isqrt(2*s+3)
    # The only prime table consulted here stops at the maximal earlier cofactor.
    small = prime_interval(2, 2*(s+1)-cap)
    alive = bytearray([1])*(high-low+1)
    for p in range(2, cap+1):
        if small(p):
            start = max(p*p, ((low+p-1)//p)*p)
            if start <= high:
                alive[start-low::p] = bytes((high-start)//p+1)
    head = as_mask(i for i, yes in enumerate(alive) if yes and (low+i) % 2)
    owners = {}
    eligible = 0
    for q in range(cap+1, s+1):
        if q % 2 and small(q):
            eligible += 1
            r = 2*(s+1)-q
            if small(r):
                n = q*r
                assert low <= n <= high and n not in owners
                assert n+(s+1-q)**2 == (s+1)**2
                owners[n] = (q, r)
    loss = as_mask(n-low for n in owners)
    assert loss & head == loss
    return Shell(s, low, high, cap, head, loss, owners, eligible)


@cache
def reverse_source(s, name):
    shell = forecast_shell(s)
    return reverse_mask(getattr(shell, name), shell.length)


@cache
def phase_mask(s, u, target_mod, p):
    shell = forecast_shell(s)
    word = as_mask(i for i in range(p) if ((s+1)**2-shell.low-i) % p not in squares(p)
                   and ((u+1)**2-target_mod+shell.low+i) % p not in squares(p))
    copies = (shell.length+p-1)//p
    return word*((1 << (p*copies))-1)//((1 << p)-1)


def reflect(upper_reverse, shift):
    return upper_reverse >> shift if shift >= 0 else upper_reverse << -shift


def choose_clip(e):
    mid = isqrt(e//2)
    best = None
    for s, u in ((mid, mid), (mid-1, mid), (mid, mid+1)):
        left, right = forecast_shell(s), forecast_shell(u)
        lo = max(left.low, e-right.high)
        hi = min(left.high, e-right.low, e//2)
        length = max(0, hi-lo+1)
        if best is None or length > best[0]:
            best = (length, s, u, lo, hi)
    return best


def predict(e):
    length, s, u, lo, hi = choose_clip(e)
    left, right = forecast_shell(s), forecast_shell(u)
    clip = ((1 << length)-1) << (lo-left.low)
    shift = left.low+right.high-e
    bank = clip & left.head & reflect(reverse_source(u, 'head'), shift)
    lower = bank & left.loss
    upper = bank & reflect(reverse_source(u, 'loss'), shift)
    winners = bank & ~(lower | upper)
    shield = bank & phase_mask(s, u, e % 13, 13)
    second = bank & phase_mask(s, u, e % 17, 17)
    combined = shield | second
    assert combined & winners == combined
    assert winners.bit_count() == (bank.bit_count()-lower.bit_count()-upper.bit_count()
                                   +(lower & upper).bit_count())
    debit = len(left.owners)+len(right.owners)
    raw = left.eligible+right.eligible
    assert bank.bit_count()-raw <= bank.bit_count()-debit <= winners.bit_count()
    sample = None if not shield else left.low+(shield & -shield).bit_length()-1
    return (s, u, lo, hi, winners, bank.bit_count(), debit, raw, shield.bit_count(),
            combined.bit_count(), (lower & upper).bit_count(), sample)


def audit_target_band():
    last = FIRST+2*(TARGETS-1)
    # Freeze every forecast before running the independent endpoint sieve.
    predictions = [predict(e) for e in range(FIRST, last+1, 2)]
    shell_ids = sorted({s for row in predictions for s in row[:2]})
    direct, bits, reversed_bits = {}, {}, {}
    for s in shell_ids:
        shell = forecast_shell(s)
        direct[s] = prime_interval(shell.low, shell.high)
        bits[s] = as_mask(n-shell.low for n in range(shell.low, shell.high+1) if direct[s](n))
        reversed_bits[s] = reverse_mask(bits[s], shell.length)
        assert shell.head & ~shell.loss == bits[s]
        print(f'S={s} cap={shell.cap} head={shell.head.bit_count()} tail_sources={shell.eligible} '
              f'earlier_pairs={len(shell.owners)} primes={bits[s].bit_count()}')
        if s == 10561:
            print(f' exact tail products (n, factors)={sorted(shell.owners.items())}')
    rails, empty_13, empty_union = {}, [], []
    double_rows, raw_nonpositive, earlier_nonpositive = 0, 0, 0
    narrowest = None
    samples = []
    for i, row in enumerate(predictions):
        e = FIRST+2*i
        s, u, lo, hi, winners, head, debit, raw, shield, combined, both, sample = row
        left, right = forecast_shell(s), forecast_shell(u)
        clip = ((1 << (hi-lo+1))-1) << (lo-left.low)
        oracle = bits[s] & clip & reflect(reversed_bits[u], left.low+right.high-e)
        assert oracle == winners
        if i % 997 == 0 or i == TARGETS-1:
            manual = as_mask(a-left.low for a in range(lo, hi+1) if direct[s](a) and direct[u](e-a))
            assert manual == winners
        counts = (head-raw, head-debit, winners.bit_count(), shield, combined)
        if narrowest is None or counts[1] < narrowest[0]:
            narrowest = (counts[1], e, s, u, head, debit, counts[2])
        rail = e % 12
        if rail in rails:
            total, old = rails[rail]
            rails[rail] = (total+1, tuple(map(min, zip(old, counts))))
        else:
            rails[rail] = (1, counts)
        if not shield:
            empty_13.append((e, combined, winners.bit_count()))
        if not combined:
            empty_union.append(e)
        raw_nonpositive += head <= raw
        earlier_nonpositive += head <= debit
        double_rows += both
        if i < 6:
            samples.append((e,s,u,lo,hi,head,debit,winners.bit_count(),shield,sample,e-sample if sample else None))
    print(f'targets={TARGETS} band=[{FIRST},{last}] double_loss_rows={double_rows} '
          f'nonpositive_raw={raw_nonpositive} nonpositive_earlier={earlier_nonpositive}')
    print(f'tightest earlier bound (margin,E,L,U,head,debit,winners)={narrowest}')
    print(f'empty at 13 (E,winners shielded by 17,total winners)={empty_13}')
    print(f'empty on combined shields={empty_union}')
    for r, (count, minima) in sorted(rails.items()):
        print(f' E%12={r} count={count} minima(raw_margin,earlier_margin,winners,mod13,union)={minima}')
    for row in samples:
        print(' E=%d L=%d U=%d clip=[%d,%d] head=%d earlier_budget=%d winners=%d '
              'shielded=%d witness=%d+%d' % row)


def audit_twin_boundary():
    short = [p for p in range(2, isqrt(30_001)+1) if trial_prime(p)]
    twin_forecasts = []
    for k in range(1, 5_001):
        m = 6*k
        cap = isqrt(m+1)
        pulses = [p for p in short if p <= cap and (m*m-1) % p == 0]
        decoders = [p for p in short if 3 <= p <= cap and (m*m+p-1) % p == 0]
        assert pulses == decoders
        twin_forecasts.append(not pulses)
    direct = prime_interval(2, 30_001)
    assert twin_forecasts == [direct(6*k-1) and direct(6*k+1) for k in range(1, 5_001)]
    for s in range(4, 401):
        shell = forecast_shell(s)
        top = shell.high
        assert top == s*(s+2)
        assert ((top in shell.owners) == bool(shell.head & (1 << (top-shell.low)))
                == (direct(s) and direct(s+2)))
    print(f'twin decoder forecasts={len(twin_forecasts)} twin slots={sum(twin_forecasts)}; '
          'full shortened-head equality checked at every shell top S=4..400')
    for s in (41, 43):
        shell = forecast_shell(s)
        active = [p for p in range(2, s+1) if direct(p)]
        gross = sum(shell.high//p-(shell.low-1)//p for p in active)
        primes = [n for n in range(shell.low, shell.high+1) if direct(n)]
        print(f'S={s} open=[{shell.low},{shell.high}] raw_strikes={gross} '
              f'distinct_strikes={shell.length-len(primes)} shell_primes={len(primes)} '
              f'earlier_tail={sorted(shell.owners.items())} first_prime={primes[0]}')
    density = Fraction(0)
    for p in range(5, 150):
        if direct(p):
            density += Fraction(1, p)
            if density > 1:
                assert p == 109
                break
    print('reciprocal sum over primes from five first exceeds one at p=109')


if __name__ == '__main__':
    check_fold_phases()
    audit_twin_boundary()
    audit_target_band()
