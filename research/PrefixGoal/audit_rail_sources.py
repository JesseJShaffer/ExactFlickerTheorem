"""Compare native square-onset emission with independent physical depths and log bounds."""
from collections import Counter
from decimal import Context, Decimal
from fractions import Fraction
from hashlib import sha256
from math import ceil, floor, isqrt, prod
import json

import gmpy2 as mp

from prime_rail_prefix import events, small_even_gates
from rail_physical_sources import HERE, LIMIT, WAVE, division_profile, prime_addresses

SCALE = 10**32
LOG = Context(prec=48)


def log_band(integer):
    # Decimal.ln is correctly rounded to nearest. Switch to exact fractions
    # before scaling and use integers for all subsequent interval operations.
    value = LOG.ln(Decimal(integer))
    return (floor(SCALE * Fraction(LOG.next_minus(value))),
            ceil(SCALE * Fraction(LOG.next_plus(value))))


def character_weight(n):
    if n % 2 == 0 or n % 3 == 0:
        return 0
    chi4 = 1 if n % 4 == 1 else -1
    chi12 = 1 if n % 12 in (1, 11) else -1
    return (2 + chi4 + chi12) // 2


def signed_band(n, phi_lo, phi_hi, log_n, log_next, c_lo, c_hi):
    h, k = n * isqrt(n), n**3 // 2
    return (phi_lo + h * c_lo - k * (log_next[1] - log_n[0]),
            phi_hi + h * c_hi - k * (log_next[0] - log_n[1]))


def smooth_passes(x, phi_lo, phi_hi, c_lo, c_hi):
    # Test 2*Phi - x^2 + 2*c*x^(3/2) without rounding the square root.
    pessimistic = x*x*SCALE - 2*phi_lo
    optimistic = x*x*SCALE - 2*phi_hi
    if optimistic > 0 and optimistic**2 > 4*c_hi**2*x**3:
        return False
    assert pessimistic <= 0 or pessimistic**2 < 4*c_lo**2*x**3
    return True


def small_replay(end):
    # Address-by-address factorization has no prime input, even for the first wave.
    fast = iter(events(end))
    next_event = next(fast, None)
    mass_lo = mass_hi = moment_lo = moment_hi = 0
    low3, high3 = log_band(3)
    low4, high4 = log_band(4)
    c_lo, c_hi = low4 - high3, high4 - low3
    failed = []
    last_smooth = None
    failed_sites = []
    anchors = {WAVE*m**4 for m in range(1, isqrt(isqrt(end // WAVE)) + 1)}
    physical_mix = Counter()
    near_boundary = []
    log_n = log_band(2)
    for n in range(2, end + 1):
        log_next = log_band(n + 1)
        profile = list(division_profile(n))
        wave, slot = divmod(n, WAVE)
        assert n == prod(p**depth for p, depth in profile) == WAVE * wave + slot
        phi_lo, phi_hi = n * mass_lo - moment_lo, n * mass_hi - moment_hi
        if n % 2 == 0:
            low, high = signed_band(n, phi_lo, phi_hi, log_n, log_next, c_lo, c_hi)
            assert low > 0 or high < 0
            if high < 0:
                failed.append(n)
        smooth_failed = n >= WAVE and not smooth_passes(n, phi_lo, phi_hi, c_lo, c_hi)
        if len(profile) == 1:
            p, depth = profile[0]
            assert next_event == (n, p, depth)
            next_event = next(fast, None)
            weight = character_weight(n)
            lo, hi = log_n if depth == 1 else log_band(p)
            mass_lo += weight * lo
            mass_hi += weight * hi
            moment_lo += n * weight * lo
            moment_hi += n * weight * hi
            physical_mix["prime" if depth == 1 else "higher_power"] += 1
        else:
            assert next_event is None or next_event[0] > n
            physical_mix["mixed"] += 1
        if smooth_failed:
            # After the event at n these are the coefficients on [n,n+1].
            last_smooth = (n, mass_lo, mass_hi, moment_lo, moment_hi)
            if n in anchors or (len(profile) == 1 and character_weight(n)):
                failed_sites.append(n)
        if 8443 <= n <= 8446:
            row = dict(n=n, wave=wave, slot=slot,
                       sources=[[p, depth, *divmod(n, p)] for p, depth in profile],
                       weight_at_address=character_weight(n))
            if n % 2 == 0:
                # Outward enclosure, in millionths of the normalized log margin.
                root = isqrt(n * SCALE**2)
                ends = [Fraction(v * 10**6, n * d) for v in (low, high)
                        for d in (root, root + 1)]
                row["normalized_margin_e6"] = [floor(min(ends)), ceil(max(ends))]
            near_boundary.append(row)
        log_n = log_next
    assert next_event is None
    n, ml, mh, kl, kh = last_smooth
    left, right = Fraction(n), Fraction(n + 1)
    def passes(x):
        return smooth_passes(x, x*ml-kl, x*mh-kh, c_lo, c_hi)
    assert not passes(left) and passes(right)
    for _ in range(24):
        mid = (left + right) / 2
        if passes(mid):
            right = mid
        else:
            left = mid
    return dict(even_checked=end // 2, failures=len(failed), last_failure=failed[-1],
                smooth_sampled_failures=len(failed_sites), last_smooth_sampled_failure=failed_sites[-1],
                last_smooth_integer_failure=n, smooth_crossing_denominator=2**24,
                smooth_crossing_numerators=[int(x * 2**24) for x in (left, right)],
                source_counts=dict(physical_mix), boundary=near_boundary), failed


def high_clips():
    clips = []
    for center in (420**2, 3**18, 32749**2, LIMIT):
        first, stop = center - 420, min(LIMIT + 1, center + 421)
        expected = [n for n in range(first, stop) if list(division_profile(n)) == [(n, 1)]]
        actual = list(map(int, prime_addresses(first, stop)))
        assert actual == expected
        clips.append(dict(first=first, stop=stop, primes=len(actual),
                          center_factors=list(division_profile(center))))
    return clips


def main():
    if not __debug__:
        raise ValueError("enable assertions for certificate checks")
    result, failures = small_replay(65536)
    with mp.context(precision=128, round=mp.RoundToNearest):
        assert failures == small_even_gates(65536, include_sites=True)["failed_sites"]
    archived = (HERE / "prime_rail_prefix.json").read_bytes()
    receipt = json.loads(archived)
    baseline = receipt["small_even"]
    assert (baseline["count"], baseline["failed"], baseline["last_failure"]) == (
        result["even_checked"], result["failures"], result["last_failure"])
    boundary = {r["n"]: r["normalized_margin_e6"] for r in result["boundary"]
                if "normalized_margin_e6" in r}
    assert boundary == {r["n"]: r["integer_log_margin_e6"] for r in baseline["boundary"]}
    assert (result["last_smooth_sampled_failure"], result["smooth_sampled_failures"]) == (
        receipt["physical"]["last_failed_checkpoint"], receipt["physical"]["failed_checkpoints"])
    print(json.dumps(dict(small=result, high_clips=high_clips(),
                          baseline_sha256=sha256(archived).hexdigest()),
                     sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
