"""Replay with the project's venv Python, -B. The JSON receipt is printed to stdout."""

import json
import sys
from collections import Counter
from pathlib import Path

from mpmath import mp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ImaginaryPrimePulseGenerator"))
from verify_2d_prime_generator import (
    b_pulse_gauss, gauss_add, gauss_conj, gauss_mul, gauss_norm,
    gauss_qr, gauss_sub, voronoi_tile,
)


RAMIFIED = (1, 1)
SPLIT = ((1, 2), (2, 1))


def test_fold(w):
    period = gauss_mul(RAMIFIED, w)
    size = gauss_norm(period)
    tile = set(voronoi_tile(period))
    lifts = []
    carries = 0
    for a in voronoi_tile(w):
        pair = []
        for raw in (a, gauss_add(a, w)):
            carry, slot = gauss_qr(raw, period)
            assert gauss_add(gauss_mul(period, carry), slot) == raw
            carries += carry != (0, 0)
            pair.append(slot)
        lifts.append(pair)

    assert len(lifts) * 2 == len(tile) == size
    assert {z for pair in lifts for z in pair} == tile
    for p in SPLIT:
        assert b_pulse_gauss(p, w)
        assert all(b_pulse_gauss(p, x) == b_pulse_gauss(p, y) for x, y in lifts)

    # One lift fires at the next ramified depth for each base row hit at the old depth.
    depth_modulus = (1, 0)
    while b_pulse_gauss(gauss_mul(depth_modulus, RAMIFIED), w):
        depth_modulus = gauss_mul(depth_modulus, RAMIFIED)
    next_modulus = gauss_mul(depth_modulus, RAMIFIED)
    for x, y in lifts:
        assert b_pulse_gauss(next_modulus, x) + b_pulse_gauss(next_modulus, y) == b_pulse_gauss(depth_modulus, x)

    # Exact phases for exp(2 pi i Re(k z / period)), in units of 1/size turns.
    counts = Counter()
    for k in tile:
        multiplier = gauss_mul(k, gauss_conj(period))
        odd = (k[0] + k[1]) % 2
        shift = size // 2 if odd else 0
        for x, y in lifts:
            delta = gauss_mul(multiplier, gauss_sub(y, x))[0] % size
            assert delta == shift
        counts["opposite" if odd else "equal"] += 1
    assert counts["equal"] == counts["opposite"] == len(lifts)
    return {"period": period, "half_step": w, "slots": size, "pairs": len(lifts),
            "modes": dict(counts), "lifts_with_carry": carries}


def test_reflection():
    period = (-5, 5)
    tile = voronoi_tile(period)
    center = (1, 2)
    rows = []
    for p in SPLIT:
        counts = [0] * 4  # neither, upper only, lower only, both
        for r in tile:
            lower = b_pulse_gauss(p, gauss_sub(center, r))
            upper = b_pulse_gauss(p, gauss_add(center, r))
            counts[2 * lower + upper] += 1
        assert counts == ([40, 0, 0, 10] if p == center else [30, 10, 10, 0])
        rows.append({"prime": p, "neither": counts[0], "upper_only": counts[1],
                     "lower_only": counts[2], "both": counts[3]})
    def parity(z):
        return 1 if (z[0] + z[1]) % 2 == 0 else -1

    disk = [z for z in tile if gauss_norm(z) <= 4]
    full_sum = sum(map(parity, tile))
    disk_sum = sum(map(parity, disk))
    assert (full_sum, len(disk), disk_sum) == (0, 13, 5)
    return {"period": period, "center": center, "strike_counts": rows,
            "full_parity_sum": full_sum, "disk_norm_limit": 4,
            "disk_slots": len(disk), "disk_parity_sum": disk_sum}


def signed_gamma_product(z):
    # W=6, v=-1. Build the two prime steps from the normalized reciprocal Gamma.
    result = mp.mpc(1)
    for d, first in ((1, 1), (2, -2), (4, 1)):
        for e, second in ((1, 1), (3, -2), (9, 1)):
            u = z / (d * e)
            result *= (mp.exp(mp.euler * u) * mp.rgamma(1 - u)) ** (first * second)
    return result


def test_gamma():
    mp.dps = 65
    offset = mp.mpc(0, "0.75")
    results = []
    for label, center in (("Gamma(4)", mp.gamma(4)), ("Gamma(1+i)", mp.gamma(1 + mp.j))):
        upper = signed_gamma_product(center + offset)
        lower = signed_gamma_product(center - offset)
        error = abs(lower - mp.conj(upper))
        conjugate_center_error = abs(signed_gamma_product(mp.conj(center) - offset) - mp.conj(upper))
        assert conjugate_center_error < mp.mpf("1e-55")
        if label == "Gamma(4)":
            assert error < mp.mpf("1e-55")
        else:
            assert error > mp.mpf("0.001")
        results.append({"center": label, "same_center_conjugation_residual": mp.nstr(error, 12),
                        "conjugate_center_residual_below_1e-55": True})
    return results


if __name__ == "__main__":
    print(json.dumps({"folds": [test_fold(w) for w in ((0, 5), (-5, 5), (0, 15))],
                      "reflection_and_clip": test_reflection(), "gamma_W6": test_gamma()}, indent=2))
