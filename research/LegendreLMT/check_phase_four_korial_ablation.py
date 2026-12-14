"""Exact finite carrier replay for the Phase 4 bank and chiral receivers."""

from collections import Counter
from hashlib import sha256
from json import dumps, loads
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
DEST = HERE / "receipt_phase_four_korial.json"


def additive_raster(max_target, prime_bank_max):
    assert isqrt(max_target) <= prime_bank_max
    sources = []
    next_hit = {}
    first_owner = [0] * (max_target + 1)
    hit_events = 0
    for n in range(2, max_target + 1):
        owner = 0
        for p in sources:
            if next_hit[p] == n:
                if owner == 0:
                    owner = p
                next_hit[p] += p
                hit_events += 1
        first_owner[n] = owner
        if owner == 0 and n <= prime_bank_max:
            sources.append(n)
            next_hit[n] = n * n
    return sources, first_owner, hit_events


def factor_species(n, sources):
    remainder = n
    factors = []
    for p in sources:
        if p * p > remainder:
            break
        while remainder // p * p == remainder:
            factors.append(p)
            remainder //= p
    if remainder > 1:
        factors.append(remainder)
    assert n == product(factors)
    return factors


def product(items):
    out = 1
    for item in items:
        out *= item
    return out


def bank_case(X, owner):
    bank = [b for b in range(X, X * X) if owner[b] == 0]
    bank_set = set(bank)
    rough = [n for n in range(X * X, X * X * X)
             if owner[n] == 0 or owner[n] >= X]
    composite = [n for n in rough if owner[n] != 0]
    product_rows = {}
    for a in bank:
        for b in bank:
            if a <= b:
                n = a * b
                if X * X <= n < X * X * X:
                    assert n not in product_rows
                    product_rows[n] = (a, b)
    assert set(composite) == set(product_rows)
    for n in composite:
        a, b = product_rows[n]
        assert a in bank_set and b in bank_set
        assert a == owner[n] and b == n // a
    left = X * X
    upper = X * X * X - 1
    open_left_rough = [n for n in rough if left < n <= upper]
    debit = sum(1 for n in product_rows if left < n <= upper)
    primes = sum(owner[n] == 0 for n in open_left_rough)
    assert primes == len(open_left_rough) - debit
    return dict(X=X, bank_count=len(bank), rough_count=len(rough),
                composite_product_count=len(composite),
                open_left_window=[left, upper],
                open_left_prime_count=primes,
                open_left_bank_debit=debit)


def corridor_case(owner):
    checks = 0
    for k in range(1, 21):
        for u in range(200, 221):
            divisor = next(p for p in (2, 3, 5, 7, 11, 211)
                           if u // p * p == u)
            n = 487410 * k + u
            assert 487410 // divisor * divisor == 487410
            assert 2 <= divisor < n and n // divisor * divisor == n
            checks += 1
    assert owner[211] == 0
    assert 487410 * 3 + 211 == 1462441
    assert 1462441 // 211 * 211 == 1462441
    assert 1462441 // 29 * 29 == 1462441
    return dict(k_tested=[1, 20], physical_offsets=[200, 220],
                additive_divisor_checks=checks,
                base_211_prime=True, k3_owner=29)


def shell_case(N, sources, owner):
    lower = N * N
    upper = lower + 2 * N
    head = isqrt(isqrt(upper))
    raw = [n for n in range(lower + 1, upper + 1) if n % 2 == 1]
    clear = [n for n in raw if owner[n] == 0 or owner[n] > head]
    composite = [n for n in clear if owner[n] != 0]
    species = Counter()
    for n in clear:
        f = factor_species(n, sources)
        if len(f) == 1:
            label = "prime"
        elif len(f) == 2 and f[0] == f[1]:
            label = "square"
        elif len(f) == 2:
            label = "semiprime"
        elif len(f) == 3 and len(set(f)) == 1:
            label = "cube"
        elif len(f) == 3 and len(set(f)) == 2:
            label = "repeated_triprime"
        elif len(f) == 3:
            label = "squarefree_triprime"
        else:
            label = "higher_depth"
        species[label] += 1
    assert species["higher_depth"] == 0
    total_prime = len(clear) - len(composite)
    assert total_prime == species["prime"]
    phases = {}
    for rail in (1, 3):
        raw_count = sum(n % 4 == rail for n in raw)
        clear_count = sum(n % 4 == rail for n in clear)
        debit = sum(n % 4 == rail for n in composite)
        actual = sum(n % 4 == rail and owner[n] == 0 for n in clear)
        assert actual == clear_count - debit
        assert raw_count >= clear_count >= min(clear_count, total_prime) >= actual
        phases[str(rail)] = dict(unconstrained_odd_slots=raw_count,
                                after_head_clear=clear_count,
                                after_total_species_bound=min(clear_count, total_prime),
                                after_chiral_bank=actual,
                                chiral_species_debit=debit)
    assert sum(v["after_chiral_bank"] for v in phases.values()) == total_prime
    return dict(N=N, shell=[lower, upper], head=head,
                rough_odd_count=len(clear), species=dict(sorted(species.items())),
                total_prime_count=total_prime, rail_upper_bounds=phases)


def build_receipt():
    max_target = 187241
    prime_bank_max = 433
    assert isqrt(max_target) <= prime_bank_max
    sources, owner, events = additive_raster(max_target, prime_bank_max)
    discarded_checks = 0
    for b in range(433, max_target + 1):
        discarded = owner[b] != 0 and owner[b] < 433
        assert (owner[b] == 0) == (not discarded)
        discarded_checks += 1
    cases = [bank_case(X, owner) for X in (7, 11, 13)]
    shells = [shell_case(N, sources, owner) for N in (67, 193, 300)]
    return dict(all_checks_ok=True, full_carrier=True,
                finite_scope="only stated X, k and N; Lean carries universal identities",
                max_target=max_target, prime_bank_max=prime_bank_max,
                prime_source_count=len(sources),
                native_operator_receipts={"additive_first_strike_events": events,
                    "discarded_433_slots": discarded_checks,
                    "bank_product_rows": sum(v["composite_product_count"] for v in cases)},
                cubic_banks=cases, corridor=corridor_case(owner), shells=shells)


def main():
    receipt = build_receipt()
    raw = dumps(receipt, sort_keys=True, indent=2) + "\n"
    if DEST.exists():
        assert loads(DEST.read_text()) == receipt
    else:
        DEST.write_text(raw)
    assert DEST.read_bytes() == raw.encode()
    print("PASS", sha256(raw.encode()).hexdigest())


if __name__ == "__main__":
    main()
