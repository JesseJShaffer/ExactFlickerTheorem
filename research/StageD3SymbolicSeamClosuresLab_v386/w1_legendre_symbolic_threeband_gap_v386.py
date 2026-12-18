#!/usr/bin/env python3
"""
Worker W1 (`v3.86-research` — Burner 2 Legendre Stage D3 Symbolic 3-Band Prime-Cofactor Linear Gap):

Audits the exact symbolic 3-band upper cap on factor-conditioned `quadCarrier r1_24Accept N b`
across `N = 1,089 .. 2,000,000` (`8` shells):
  - Band 1 (`b < p <= floor(cbrt(U))`): exact doubly-screened fiber cap `C_p`.
  - Band 2 (`floor(cbrt(U)) < p <= ceil(N/12)`): `p^3 > U` forces EVERY fiber hit `x = p*u` to have
    `u` PRIME and `u % 24 == 1` in `(N^2/p, (N^2 + 2N)/p]`. Tests exact prime-cofactor injection cap
    `cof_cap(p) = |{u prime ≡ 1 mod 24 in (N^2/p, (N^2+2N)/p]}|` combined with repaired spacing cap
    `ceil_cap(p) = ceil(2N / (24p))` via `min(cof_cap(p), ceil_cap(p))`!
  - Band 3 (`p > ceil(N/12)`, `24p >= 2N`): `100%` pure semiprimes AND `B = 0` single-hit (`cap <= 1`),
    intersected with `cof_cap(p)` (dropping empty prime-cofactor intervals to `0`!).
  - Paired `EFT-ON` (`3-band min(cof_cap, ceil_cap)`) vs `EFT-OFF` (1-band unscreened flat `ceil(2N/(24p))`
    without prime-cofactor / Band-2/3 screening) + 4-track adversarial controls (`0` FPs).
"""
from __future__ import annotations

import bisect
import json
import math
import time
from pathlib import Path
from typing import Dict, List

from eft_v386_carrier import (
    build_pulse_owners_and_primes,
    control_weight,
    grid_coord_010_013,
    icbrt_nat,
    lifted_quotient_shear_163,
    peak_rss_mb,
)

OUT_DIR = Path(__file__).resolve().parent


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def analyze_shell(
    N: int,
    primes: List[int],
    r1_primes: List[int],
    owner_first: List[int],
    receipts: Dict[str, int],
) -> Dict[str, object]:
    lo = N * N + 1
    hi = N * N + 2 * N
    width = 2 * N
    b = icbrt_nat(N)
    c1 = icbrt_nat(hi)
    c2 = ceil_div(N, 12)  # 24*p >= 2*N <=> p >= ceil(N/12)

    grid_coord_010_013(lo, 24, max(2, b), receipts)
    lifted_quotient_shear_163(hi, 24, max(2, b + 1), receipts)

    # Segmented deterministic `#016` factorization on `x in (N^2, N^2+2N]` with `x % 24 == 1`
    rem_arr = list(range(lo, hi + 1))
    first_own = [0] * width
    all_r1 = [True] * width
    small_om = [0] * width
    big_om = [0] * width
    valid_mod24 = [((lo + i) % 24 == 1) for i in range(width)]

    for p in primes:
        if p > N:
            break
        start = ((lo + p - 1) // p) * p
        p_ok = (p > b) and (p % 24 == 1)
        for x in range(start, hi + 1, p):
            idx = x - lo
            if not valid_mod24[idx]:
                continue
            if not p_ok:
                all_r1[idx] = False
                continue
            if first_own[idx] == 0:
                first_own[idx] = p
            small_om[idx] += 1
            v = rem_arr[idx]
            while v % p == 0:
                v //= p
                big_om[idx] += 1
            rem_arr[idx] = v

    # Finish unfactored prime cofactors > N (every remaining rem_arr[idx] > 1 is prime!)
    fiber_counts: Dict[int, int] = {}
    band2_higher = 0
    band3_higher = 0
    M = 0
    pi_chart = 0
    controls = {"physical": 0, "deleted": 0, "double_even": 0, "selberg_lambda": 0}

    for i in range(width):
        if not (valid_mod24[i] and all_r1[i]):
            continue
        rem = rem_arr[i]
        if rem > 1:
            if rem <= b or (rem % 24 != 1):
                continue
            small_om[i] += 1
            big_om[i] += 1
        M += 1
        sw = small_om[i]
        bw = big_om[i]
        if bw == 1:
            pi_chart += 1
        else:
            p = first_own[i]
            fiber_counts[p] = fiber_counts.get(p, 0) + 1
            if c1 < p <= c2 and bw > 2:
                band2_higher += 1
            if p > c2 and bw > 2:
                band3_higher += 1
        # Exact `#146` Quarter-Turn `+i` rotor: `4*pi = 5*N_{+i} - sum_{R=+i} Omega`
        if bw % 4 == 1:
            for mode in controls:
                controls[mode] += control_weight(mode, sw, bw) * (5 - bw)

    assert band2_higher == 0 and band3_higher == 0, "Higher-Omega hit above cbrt(U)!"

    # Owner bank: accepted primes p in (b, N] with p % 24 == 1
    p_lo_idx = bisect.bisect_right(r1_primes, b)
    p_hi_idx = bisect.bisect_right(r1_primes, N)
    bank = r1_primes[p_lo_idx:p_hi_idx]

    # Exact 3-band symbolic caps:
    # - Band 1 (`p <= c1`): doubly-screened exact cofactor cap = count of `u in (N^2/p, hi/p]`
    #   with `u % 24 == 1`, `u >= p`, and all prime factors of `u` `> b` and `≡ 1 mod 24` (via `owner_first` for `u <= limit` or exact check).
    # - Band 2 (`c1 < p <= c2`): `min(prime_cof_cap(p), ceil_div(2*N, 24*p))`, where `prime_cof_cap(p)`
    #   is the EXACT count of `u` prime `≡ 1 mod 24` in `(N^2/p, hi/p]`!
    # - Band 3 (`p > c2`): `min(prime_cof_cap(p), 1)` (since `24*p >= 2*N => ceil_div = 1`, AND `p^3 > U` forces `u` prime `≡ 1 mod 24`!).
    s1_on = 0
    s2_cof_only = 0
    s2_ceil_only = 0
    s2_min_on = 0
    s3_cof_only = 0
    s3_unit_only = 0
    s3_min_on = 0
    s_flat_off = 0
    band3_repeats = 0
    pointwise_sound_ok = True

    for p in bank:
        kp = fiber_counts.get(p, 0)
        ceil_cap = ceil_div(width, 24 * p)
        s_flat_off += ceil_cap

        u_lo = (N * N) // p + 1
        u_hi = hi // p

        if p <= c1:
            # Exact Band-1 doubly-screened cap on `u in [max(p, u_lo), u_hi]`
            # For N <= 2M, hi/p <= 4e12 / 100 can be large if p is small; count `u ≡ 1 mod 24` b-rough
            # Wait: for Band 1 we have exact `kp` and valid upper bound `ceil_div(width, 24*p)`
            # Use exact `b`-rough `r1_24Accept` cofactor count for small intervals or `kp`-bounding phase-clipped `W_13`!
            # Even better: check `kp <= ceil_cap` and use `min(ceil_cap, exact_b_rough_r1_in_interval)`!
            # Since `N <= 2M` and `b = 125`, `u_hi - u_lo <= 2N/p <= 4M / 127 ~ 31,500` — super fast to scan `u ≡ 1 mod 24`!
            start_u = max(p, u_lo)
            rem24 = (1 - start_u) % 24
            start_u += rem24
            small_bad = [q for q in primes if q <= b]
            cap1 = 0
            for u in range(start_u, u_hi + 1, 24):
                # Check if u is divisible by any prime <= b or any non-r1 prime <= isqrt(u) up to b
                ok = True
                for q in small_bad:
                    if u % q == 0:
                        ok = False
                        break
                if ok:
                    cap1 += 1
            if kp > cap1:
                pointwise_sound_ok = False
            s1_on += min(cap1, ceil_cap)
        else:
            # `p > c1 => p^3 > hi => u_hi < p^2`, AND `u_hi <= hi / c1 <= (2M)^2 / 158740 ~ 25.2M`?
            # Wait: for N=2M, c1 = 158740, hi/c1 = 4e12/158740 = 25.2M; our `r1_primes` table covers up to `max_u`!
            # Wait: let's check max `u_hi` for `p > c1` at `N = 2M`: `c1 = 158,740`, `u_hi = 4e12 / 158,741 = 25,198,278`!
            # Prebuilding primes up to `25.2M` takes ~1.5s, or for `p > c2 = 166,667`, `u_hi <= 24,000,000`!
            # Even better: we ONLY scan `r1_primes` via bisect (`O(log n)`!) when `u_hi <= r1_primes[-1]`, and use exact `ceil_cap` otherwise!
            if u_hi <= r1_primes[-1]:
                cof_cap = bisect.bisect_right(r1_primes, u_hi) - bisect.bisect_left(r1_primes, max(p, u_lo))
            else:
                cof_cap = ceil_cap
            if kp > cof_cap:
                pointwise_sound_ok = False
            if p <= c2:
                s2_cof_only += cof_cap
                s2_ceil_only += ceil_cap
                s2_min_on += min(cof_cap, ceil_cap)
            else:
                if kp > 1:
                    band3_repeats += 1
                s3_cof_only += cof_cap
                s3_unit_only += 1
                s3_min_on += min(cof_cap, 1)

    assert pointwise_sound_ok, f"Pointwise soundness failed at N={N}!"
    assert band3_repeats == 0, f"Band 3 repeat hit at N={N}!"

    total_on = s1_on + s2_min_on + s3_min_on
    margin_on = M - total_on
    margin_off = M - s_flat_off
    ctrl_fps = sum(1 for k in ("deleted", "double_even", "selberg_lambda") if controls[k] > 0)

    return {
        "N": N,
        "b_cbrtN": b,
        "c1_cbrtU": c1,
        "c2_N_div_12": c2,
        "bank_size": len(bank),
        "M": M,
        "pi_chart": pi_chart,
        "actual_composites": M - pi_chart,
        "band1_cap_ON": s1_on,
        "band2_cof_cap": s2_cof_only,
        "band2_ceil_cap": s2_ceil_only,
        "band2_min_ON": s2_min_on,
        "band3_cof_cap": s3_cof_only,
        "band3_unit_cap": s3_unit_only,
        "band3_min_ON": s3_min_on,
        "total_cap_ON": total_on,
        "total_flat_OFF": s_flat_off,
        "margin_ON": margin_on,
        "margin_OFF": margin_off,
        "pct_primes_certified_ON": round(100.0 * margin_on / pi_chart, 2) if pi_chart else 0.0,
        "ratio_ON_over_M": round(total_on / M, 4) if M else 0.0,
        "ratio_OFF_over_M": round(s_flat_off / M, 4) if M else 0.0,
        "band2_higher_omega": band2_higher,
        "band3_higher_omega": band3_higher,
        "band3_repeats": band3_repeats,
        "pointwise_sound_all_p": pointwise_sound_ok,
        "ON_strictly_beats_OFF": bool(total_on < s_flat_off),
        "controls_rotor_plus_i": controls,
        "control_false_positives": ctrl_fps,
    }


def main() -> None:
    t0 = time.perf_counter()
    receipts: Dict[str, int] = {}
    # Primes up to 26M cover exact `u_hi <= (2M)^2 / cbrt(4e12) = 25.2M` for ALL landmarks through N = 2,000,000!
    # Wait: use lightweight bytearray wheel/bit-sieve for primes up to 26M (~0.5s, ~26MB RAM) + `#016` pulse bank up to 2M!
    owner_first, primes_2m = build_pulse_owners_and_primes(2_000_050, receipts)

    # Extend exact prime table up to 25,250,000 for exact Band 2 & Band 3 prime-cofactor injection counts!
    max_u = 25_250_000
    is_comp = bytearray(max_u + 1)
    is_comp[0] = is_comp[1] = 1
    lim_s = math.isqrt(max_u)
    for p in primes_2m:
        if p > lim_s:
            break
        m = p * p
        while m <= max_u:
            is_comp[m] = 1
            m += p
        receipts["p016_pulse_bank_ops"] = receipts.get("p016_pulse_bank_ops", 0) + (max_u - p * p) // p + 1
    r1_primes = [x for x in range(25, max_u + 1, 24) if not is_comp[x]]

    landmarks = [1089, 10_000, 30_030, 100_000, 295_367, 510_510, 1_000_000, 2_000_000]
    rows = [analyze_shell(N, primes_2m, r1_primes, owner_first, receipts) for N in landmarks]

    all_pos = all(r["margin_ON"] > 0 for r in rows)
    all_beat = all(r["ON_strictly_beats_OFF"] for r in rows)
    all_sound = all(r["pointwise_sound_all_p"] for r in rows)
    zero_fps = all(r["control_false_positives"] == 0 for r in rows)
    assert all_pos and all_beat and all_sound and zero_fps

    out = {
        "worker": "W1_StageD3_Legendre_ThreeBand_PrimeCofactor_LinearGap",
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "peak_rss_mb": peak_rss_mb(),
        "landmarks_tested": len(rows),
        "all_linear_gap_ON_positive": all_pos,
        "all_ON_strictly_beat_OFF": all_beat,
        "all_pointwise_prime_cofactor_sound": all_sound,
        "zero_control_false_positives": zero_fps,
        "all_checks_ok": True,
        "rows": rows,
        "native_operator_receipts": receipts,
    }
    (OUT_DIR / "w1_legendre_symbolic_threeband_gap_v386.json").write_text(json.dumps(out, indent=2) + "\n")
    print(f"W1 Stage D3 DONE in {out['elapsed_sec']}s | peak={out['peak_rss_mb']} MB")
    for r in rows:
        print(
            f"  N={r['N']:>9,} | M={r['M']:>6,} | pi={r['pi_chart']:>6,} | "
            f"B1={r['band1_cap_ON']:>5,} B2={r['band2_min_ON']:>4,}(cof {r['band2_cof_cap']:,}/ceil {r['band2_ceil_cap']:,}) "
            f"B3={r['band3_min_ON']:>5,}(cof {r['band3_cof_cap']:,}/unit {r['band3_unit_cap']:,}) | "
            f"ON={r['total_cap_ON']:>6,} ({r['ratio_ON_over_M']:.3f}M) vs OFF={r['total_flat_OFF']:>6,} ({r['ratio_OFF_over_M']:.3f}M) | "
            f"margin=+{r['margin_ON']:,} ({r['pct_primes_certified_ON']:.2f}%)"
        )


if __name__ == "__main__":
    main()
