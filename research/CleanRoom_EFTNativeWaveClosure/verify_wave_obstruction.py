"""Exact finite replay of the native full-wave and adjacent-wave predicates.

This checks physical addresses with floor-difference Flicker pulses at every
prime source up to the local square cutoff.  It is a regression probe, not an
all-N proof of Legendre's conjecture.
"""

import json
from collections import Counter
from math import factorial, isqrt


def source_bank(limit):
    """Grow the source bank by first proper-divisor incidence, without a sieve."""
    primes = []
    for n in range(2, limit + 1):
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
    return primes


def pulse(n, p):
    return n // p - (n - 1) // p


def first_owner(n, bank):
    return next((p for p in bank if p * p <= n and pulse(n, p)), None)


def independent_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def replay_first_obstructions(anchor, phase, start=1):
    bank = source_bank(isqrt(200000))
    first_dead = None
    first_double = None
    last_dead = False
    checked = 0
    for j in range(start, 200000 // anchor):
        lo = j * anchor + phase
        owners = [(n, first_owner(n, bank)) for n in range(lo, lo + anchor)]
        assert all((owner is None) == independent_prime(n) for n, owner in owners)
        dead = all(owner is not None for _, owner in owners)
        if dead and first_dead is None:
            first_dead = j
        if dead and last_dead:
            first_double = j - 1
            break
        last_dead = dead
        checked += anchor
    assert first_dead is not None and first_double is not None
    return {
        "anchor": anchor,
        "phase": phase,
        "start": start,
        "J1_index": first_dead,
        "J1_start": first_dead * anchor + phase,
        "J2_index": first_double,
        "J2_start": first_double * anchor + phase,
        "J2_end_exclusive": (first_double + 2) * anchor + phase,
        "physical_addresses_independently_checked": checked + anchor,
    }


def factorial_corridor(anchor, phase, run_length, start=1):
    """Check the explicit witness used by fwo_corridor_run_from."""
    last = (run_length + 1) * anchor + phase - 1
    F = (start + 1) * factorial(last)
    assert F % anchor == 0
    j = F // anchor + 1
    assert j > start
    addresses = []
    for i in range(run_length):
        for k in range((i + 1) * anchor + phase, (i + 2) * anchor + phase):
            x = F + k
            assert 1 < k < x and F % k == 0 and x % k == 0
            addresses.append(x)
    assert len(addresses) == run_length * anchor
    return {
        "anchor": anchor,
        "phase": phase,
        "run_length": run_length,
        "factorial_argument": last,
        "start_wave_index": str(j),
        "first_address": str(addresses[0]),
        "last_address": str(addresses[-1]),
        "composite_witnesses_checked": len(addresses),
    }


def stage_replay(anchor, phase, J2, first_shell, takeover_shell):
    """Replay the two-wave placement and finite-prefix horizon exactly."""
    assert (takeover_shell - 1) * (takeover_shell - 1) + anchor < J2 * anchor + phase
    bank = source_bank(isqrt(takeover_shell * takeover_shell))
    maximum_pair_start = 0
    for N in range(first_shell, takeover_shell):
        assert anchor <= N and 3 * anchor <= 2 * N + 1
        j = (N * N + 1 - phase + anchor - 1) // anchor
        start = j * anchor + phase
        assert 1 <= j < J2
        assert N * N < start <= N * N + anchor
        assert start + 2 * anchor <= (N + 1) * (N + 1)
        left_live = any(first_owner(x, bank) is None for x in range(start, start + anchor))
        right_live = any(first_owner(x, bank) is None for x in range(start + anchor, start + 2 * anchor))
        assert left_live or right_live
        maximum_pair_start = max(maximum_pair_start, start)
    return {
        "anchor": anchor,
        "phase": phase,
        "first_shell": first_shell,
        "takeover_shell_exclusive": takeover_shell,
        "shells_checked": takeover_shell - first_shell,
        "J2_index": J2,
        "largest_selected_pair_start": maximum_pair_start,
        "stage_threshold_lhs": (takeover_shell - 1) * (takeover_shell - 1) + anchor,
        "stage_threshold_rhs": J2 * anchor + phase,
    }


def required_stage_index(anchor, next_anchor, phase):
    """Exact J2 threshold needed to hand off to the next pair-placeable width."""
    takeover = 3 * next_anchor // 2
    threshold = (takeover - 1) * (takeover - 1) + anchor
    return {
        "anchor": anchor,
        "next_anchor": next_anchor,
        "phase": phase,
        "first_next_pair_placeable_shell": takeover,
        "threshold_lhs": threshold,
        "required_J2_index": (threshold - phase) // anchor + 1,
    }


def addressed_example(anchor, phase, wave, slot, source):
    """Retain the physical, wave, source, quotient, remainder, and depth fields."""
    x = wave * anchor + phase + slot
    quotient, remainder = divmod(x, source)
    assert 0 <= slot < anchor and remainder == 0
    assert source * source <= x and pulse(x, source) == 1
    depth = 0
    rest = x
    while rest % source == 0:
        rest //= source
        depth += 1
    assert source * quotient + remainder == x
    return {"anchor": anchor, "phase": phase, "t_wave": wave, "r_slot": slot,
            "physical_address": x, "source": source, "u_cof": quotient,
            "rem": remainder, "source_depth": depth, "remaining_cofactor": rest}


def factor_species(n, bank):
    rest = n
    factors = []
    for p in bank:
        if p * p > rest:
            break
        while rest % p == 0:
            factors.append(p)
            rest //= p
    if rest > 1:
        factors.append(rest)
    assert all(independent_prime(p) for p in factors)
    product = 1
    for p in factors:
        product *= p
    assert product == n
    return factors


def dead_pair_species_profile(anchor, phase, wave):
    """Exact physical, all-proper-source, LPF, and species ledger on a pair."""
    upper = (wave + 2) * anchor + phase - 1
    bank = source_bank(isqrt(upper))
    anchor_sources = [p for p in bank if anchor % p == 0]
    cutoff = 0
    while (cutoff + 1) * (cutoff + 1) * (cutoff + 1) <= upper:
        cutoff += 1
    rows = []
    for arm in range(2):
        for slot in range(anchor):
            x = (wave + arm) * anchor + phase + slot
            if any(pulse(x, p) for p in anchor_sources):
                continue
            factors = factor_species(x, bank)
            proper = [p for p in bank if p * p <= x and pulse(x, p)]
            assert proper and proper[0] == factors[0] and not independent_prime(x)
            head_clear = all(not pulse(x, p) for p in bank if p <= cutoff)
            rows.append({"arm": arm, "t_wave": wave + arm, "r_slot": slot,
                         "physical_address": x, "proper_sources": proper,
                         "first_owner": proper[0], "u_cof": x // proper[0], "rem": 0,
                         "factorization": factors, "bigOmega": len(factors),
                         "littleOmega": len(set(factors)), "head_clear": head_clear})
    rough = [row for row in rows if row["head_clear"]]
    assert len(rows) == 16 and len(rough) == 6
    assert all(row["bigOmega"] == 2 for row in rough)
    return {"anchor": anchor, "phase": phase, "first_wave_index": wave,
            "cube_root_cutoff": cutoff, "coprime_slot_count": len(rows),
            "head_clear_count": len(rough), "head_clear_prime_count": 0,
            "head_clear_pure_P2_count": len(rough),
            "omega_histogram": dict(sorted(Counter(row["bigOmega"] for row in rows).items())),
            "first_owner_histogram": dict(sorted(Counter(row["first_owner"] for row in rows).items())),
            "rows": rows}


def dead_pair_inside_live_shell_control(N, anchor, phase, wave):
    lower, upper = N * N, (N + 1) * (N + 1)
    pair_start = wave * anchor + phase
    assert lower < pair_start and pair_start + 2 * anchor <= upper
    bank = source_bank(isqrt(upper - 1))
    primes = [x for x in range(lower + 1, upper) if first_owner(x, bank) is None]
    assert all(independent_prime(x) for x in primes)
    assert all(first_owner(x, bank) is not None for x in range(pair_start, pair_start + 2 * anchor))
    return {"shell_index": N, "lower_square": lower, "upper_square": upper,
            "dead_pair_start": pair_start, "dead_pair_end_exclusive": pair_start + 2 * anchor,
            "prime_count_elsewhere_in_shell": len(primes), "first_prime": primes[0]}


def selected_frame_species_replay(N, anchor, phase, wave):
    """Check the physical head = prime + straddling P-2 balance on one wave."""
    lower, upper = N * N, (N + 1) * (N + 1)
    start = wave * anchor + phase
    assert lower < start and start + anchor <= upper
    z = 0
    while (z + 1) * (z + 1) * (z + 1) <= upper - 1:
        z += 1
    assert z <= N and upper - 1 < (z + 1) * (z + 1) * (z + 1)
    bank = source_bank(isqrt(upper - 1))
    head = primes = debit = 0
    for x in range(start, start + anchor):
        factors = factor_species(x, bank)
        clear = all(not pulse(x, p) for p in bank if p <= z)
        prime = independent_prime(x)
        assert prime == (len(factors) == 1)
        if clear:
            head += 1
            if prime:
                primes += 1
            else:
                assert len(factors) == 2
                assert z < factors[0] <= N < factors[1]
                debit += 1
    assert head == primes + debit
    return {"N": N, "anchor": anchor, "phase": phase, "wave": wave,
            "start": start, "end_exclusive": start + anchor, "cube_head": z,
            "head_clear": head, "prime": primes, "straddling_P2": debit,
            "strict_surplus": debit < head}


if __name__ == "__main__":
    finite = [replay_first_obstructions(a, d) for a, d in ((6, 0), (6, 1), (30, 0), (30, 1))]
    corridors = [factorial_corridor(a, d, m) for a, d, m in ((6, 1, 1), (6, 1, 2), (30, 1, 1), (30, 1, 2))]
    assert next(x for x in finite if x["anchor"] == 6 and x["phase"] == 1)["J1_index"] == 15
    assert next(x for x in finite if x["anchor"] == 6 and x["phase"] == 1)["J2_index"] == 19
    stages = [stage_replay(a, d, next(x for x in finite if x["anchor"] == a and x["phase"] == d)["J2_index"], lo, hi)
              for a, d, lo, hi in ((6, 0, 9, 11), (6, 1, 9, 11), (30, 0, 45, 315), (30, 1, 45, 315))]
    required = [required_stage_index(a, b, d) for a, b in ((6, 30), (30, 210), (210, 2310), (2310, 30030))
                for d in (0, 1)]
    examples = [addressed_example(6, 1, 15, 0, 7), addressed_example(6, 1, 20, 0, 11)]
    dead_pair = dead_pair_species_profile(30, 1, 4484)
    shell_control = dead_pair_inside_live_shell_control(366, 30, 1, 4484)
    frame_balances = [selected_frame_species_replay(366, 30, 1, j)
                      for j in (4466, 4484, 4485)]
    print(json.dumps({"finite_wave_replay": finite, "factorial_corridors": corridors,
                      "stage_replay": stages, "next_stage_requirements": required,
                      "addressed_examples": examples,
                      "first_A30_double_dead_species_profile": dead_pair,
                      "dead_pair_inside_live_shell_control": shell_control,
                      "selected_frame_species_balances": frame_balances}, indent=2, sort_keys=True))
