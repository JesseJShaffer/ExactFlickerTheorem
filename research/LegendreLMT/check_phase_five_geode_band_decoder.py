"""Deterministic integer/rational Phase 5 physical-carrier replay."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from json import dumps
from math import comb, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
DEST = HERE / "receipt_phase_five_geode_band.json"


def source_bank(prime_bank_max):
    max_target = prime_bank_max * prime_bank_max
    assert isqrt(max_target) <= prime_bank_max
    sources = []
    first_owner = [0] * (prime_bank_max + 1)
    next_hit = {}
    for n in range(2, prime_bank_max + 1):
        owner = 0
        for p in sources:
            if next_hit[p] == n:
                if owner == 0:
                    owner = p
                next_hit[p] += p
        first_owner[n] = owner
        if owner == 0:
            sources.append(n)
            next_hit[n] = n * n
    return sources


def proper_sources(n, sources):
    out = []
    for p in sources:
        if p * p > n:
            break
        # Native D_{p,1}(A,t,r): the adjacent quotient difference is its
        # divisibility pulse after n = A*t+r is reconstructed.
        pulse = n // p - (n - 1) // p
        if pulse == 1:
            quotient, rem = divmod(n, p)
            assert rem == 0 and p * quotient == n
            out.append(p)
    return out


def witness_case(sources):
    n = 106913
    factors = [17, 19, 331]
    assert n == 17 * 19 * 331
    assert all(p in sources for p in factors)
    assert 17 * 17 <= n and 19 * 19 <= n < 331 * 331
    proper = proper_sources(n, sources)
    assert proper == [17, 19]
    return dict(n=n, factors=factors, proper_sources=proper,
                rank=len(proper), terminal_square_above_n=True)


def gate_427():
    D = 427
    assert D == 7 * 61
    residues = {p: {(a * a) % p for a in range(1, p)} for p in (7, 61)}

    def chi(x):
        out = 1
        for p in (7, 61):
            r = x % p
            if r == 0:
                return 0
            out *= 1 if r in residues[p] else -1
        return out

    hist = {"plus": Counter(), "minus": Counter()}
    for r in range(1, D):
        sign = chi(r)
        if sign == 0:
            continue
        rail = "plus" if sign == 1 else "minus"
        hist[rail][chi(r * r - 1)] += 1
    for rail in ("plus", "minus"):
        assert [hist[rail][s] for s in (-1, 0, 1)] == [58, 64, 58]
    admitted = Fraction(64 + 58, 58 + 64 + 58)
    assert admitted == Fraction(61, 90)
    return dict(D=D, factorization=[7, 61],
                per_sign={rail: [hist[rail][s] for s in (-1, 0, 1)]
                          for rail in ("plus", "minus")},
                admission_per_sign=f"{admitted.numerator}/{admitted.denominator}")


def band_case():
    v = [Fraction(1), Fraction(0), Fraction(0), Fraction(-1)]
    even_weight = [Fraction(1) for _ in v]
    odd_weight = [Fraction(1), Fraction(0), Fraction(0), Fraction(-1)]
    assert v == [-v[-i - 1] for i in range(len(v))]
    assert even_weight == list(reversed(even_weight))
    assert odd_weight == [-odd_weight[-i - 1] for i in range(len(v))]
    dc = sum(v)
    cosine = sum(a * b for a, b in zip(even_weight, v))
    sine = sum(a * b for a, b in zip(odd_weight, v))
    energy = cosine * cosine + sine * sine
    D, R = Fraction(3), Fraction(1)
    assert dc == cosine == 0 and sine == 2 and energy == 4
    assert D + R > 0 and D - R > 0 and abs(R) < D
    return dict(vector=[str(x) for x in v], dc=str(dc),
                cosine=str(cosine), sine=str(sine), band_energy=str(energy),
                D=str(D), R=str(R), lower_quadratic=str(D + R),
                upper_quadratic=str(D - R))


def shell_case(sources):
    N, A = 10000, 30030
    L, U = N * N + 1, (N + 1) * (N + 1)
    max_target = U - 1
    prime_bank_max = 10001
    assert isqrt(max_target) <= prime_bank_max
    next_aligned = L if L % A == 0 else A * (L // A + 1)
    B = min(U, next_aligned)
    C = max(B, A * (U // A))
    assert L <= B <= C <= U
    assert B - L < A and U - C < A
    assert B == U and C == U  # This shell is shorter than one wave.

    ranks = [0] * (U - L)
    hit_events = 0
    for p in sources:
        first = ((L + p - 1) // p) * p
        for x in range(first, U, p):
            if p * p <= x:
                pulse = x // p - (x - 1) // p
                quotient, rem = divmod(x, p)
                assert pulse == 1 and rem == 0 and p * quotient == x
                ranks[x - L] += 1
                hit_events += 1
    assert hit_events == sum(ranks)

    def moment(lo, hi, k, rail):
        return sum(comb(ranks[x - L], k) for x in range(lo, hi)
                   if rail == 0 or x % 4 == rail)

    pieces = ((L, B), (B, C), (C, U))
    for x in range(L, U):
        t_wave, r_slot = divmod(x, A)
        assert 0 <= r_slot < A and A * t_wave + r_slot == x
        assert sum(lo <= x < hi for lo, hi in pieces) == 1
    ledger = {}
    for rail in (0, 1, 3):
        for k in range(4):
            whole = moment(L, U, k, rail)
            parts = [moment(lo, hi, k, rail) for lo, hi in pieces]
            assert whole == sum(parts)
            ledger[f"rail{rail}_moment{k}"] = dict(whole=whole, pieces=parts)
    return dict(N=N, anchor=A, physical_interval=[L, U],
                cuts=[B, C], piece_lengths=[hi - lo for lo, hi in pieces],
                full_tiles=0, square_cutoff=isqrt(max_target),
                source_primes=len(sources), source_hit_events=hit_events,
                exact_prime_rows=sum(r == 0 for r in ranks),
                exact_rank_two_rows=sum(r == 2 for r in ranks),
                moments=ledger)


def complete_tile_case():
    # A longer physical clip exercises a nonempty aligned middle. The
    # prescribed N=10,000 shell above is shorter than the 13# wavelength.
    A = 30030
    L = 100000001
    U = L + 3 * A + 97
    B = min(U, A * ((L + A - 1) // A))
    C = max(B, A * (U // A))
    assert L <= B <= C <= U and (C - B) // A >= 2
    assert B - L < A and U - C < A

    def periodic_weight(x):
        return int(x % A == 0) - int(x % A == 15000)

    assert sum(periodic_weight(r) for r in range(A)) == 0
    parts = [sum(periodic_weight(x) for x in range(lo, hi))
             for lo, hi in ((L, B), (B, C), (C, U))]
    assert parts == [-1, 0, 1]
    assert sum(parts) == sum(periodic_weight(x) for x in range(L, U))
    return dict(anchor=A, physical_interval=[L, U], cuts=[B, C],
                complete_tiles=(C - B) // A,
                periodic_weights={"0": 1, "15000": -1},
                three_piece_discrepancy=parts)


def main():
    sources = source_bank(10001)
    shell = shell_case(sources)
    receipt = dict(evidence_class="finite_complete_carrier", all_checks_ok=True,
                   witness=witness_case(sources), gate=gate_427(),
                   band=band_case(), shell=shell,
                   complete_tile=complete_tile_case(),
                   native_operator_receipts=dict(additive_prime_source_bank=len(sources),
                                                 proper_source_hits=shell["source_hit_events"],
                                                 quotient_slot_roundtrip=shell["physical_interval"][1] - shell["physical_interval"][0]))
    data = (dumps(receipt, sort_keys=True, separators=(",", ":")) + "\n").encode()
    DEST.write_bytes(data)
    print("PASS", sha256(data).hexdigest())


if __name__ == "__main__":
    main()
