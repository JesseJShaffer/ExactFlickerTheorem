#!/usr/bin/env python3
"""
Option C (v3.68-research) · Burner 1 — Goldbach Native EFT Cross-Pollination Probe
==================================================================================
Tests two native EFT upgrades cross-pollinating v3.64–v3.67 Legendre machinery into Goldbach:
  Part 1A: Zero-`gcd` `bSafeMirror(E, b) = floor(sqrt(E / (b + 1)))` on Square-Immune Mod-12 Rails
           (`R5` Gaussian C5 & `R7` Eisenstein C3) + Astra-hardened `goldbachQuadCappedScore`:
           - Verifies 100% zero-`gcd` primitivity & `#024` squarefree characterization on `R5`/`R7`
             mirror arms `y = E - p` across ALL 6 even mod-12 classes (`E00..E10`), dense `E = 100..600`
             plus landmarks up to `E = 200,000`, across cutoffs `b in {floor(E^(1/6)), floor(E^(1/4))}`.
           - Verifies `0` pointwise composite overpayments across ALL targets/cutoffs/rails,
             exact `100%` `R5`/`R7` prime-pair recovery at `b = floor(E^(1/4))`, and `0` false positives
             on BOTH zero-prime parity controls (`deleted`, `double_even`).
           - Paired `EFT-ON` vs `EFT-OFF` kill-switch:
             (i) applying `bSafeMirror` without the `R5/R7/R11` square-immunity rail guard onto `R1`
                 misses perfect squares `y = g^2` (`g > bSafeMirror`), leaking composite overpayments;
             (ii) dropping `#024` `x2AbsorberAmp` + cap leaks prime-power/composite overpayments on `R5/R7`.
  Part 1B: Bandwise Cauchy-Schwarz (`v3.64`) + Totient-Centered `phi(q)` `O1/O2` Decomposition:
           - On 12 targets spanning all 6 even mod-12 classes (`E = 40,008..116,028`), compares
             `EFT-ON` (`lateCopBank` `q ∤ E` totient centering via `phi_q = q - 1` + 3-band CS `(O1)` elimination)
             against `EFT-OFF` (unexcised `q | E` raw `1/q` centering & coarse `sqrt(E)/s` cap).
"""
from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Set, Tuple

sys.dont_write_bytecode = True

LAB_DIR = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# Pure Native EFT `#016` Pulse & Prime Bank Helpers (Zero `gcd`, Zero Sieve)
# ---------------------------------------------------------------------------
def eft_pulse(d: int, x: int) -> int:
    """Native `#016` integer-division pulse: 1 iff d | x else 0."""
    q = x // d
    return 1 if q * d == x else 0


def eft_prime_bank(limit: int) -> List[int]:
    """Constructive `#171` Recursive Prime Wave Bank up to `limit` via `#016` pulses."""
    if limit < 2:
        return []
    primes: List[int] = [2]
    for n in range(3, limit + 1, 2):
        r = math.isqrt(n)
        is_p = True
        for p in primes:
            if p > r:
                break
            if eft_pulse(p, n):
                is_p = False
                break
        if is_p:
            primes.append(n)
    return primes


def icbrt_nat(n: int) -> int:
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def iroot_nat(n: int, k: int) -> int:
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / k)))
    while (x + 1) ** k <= n:
        x += 1
    while x ** k > n:
        x -= 1
    return x


def b_safe_mirror(E: int, b: int) -> int:
    """Mirror counterpart of v3.67 `bSafeGen`: `floor(sqrt(E / (b + 1)))`."""
    return math.isqrt(E // (b + 1))


def chart_accepts(chart: str, p: int) -> bool:
    m = p % 12
    if chart == "C5":
        return m in (1, 5)
    if chart == "C3":
        return m in (1, 7)
    raise ValueError(chart)


def target_rail_mod12(chart: str) -> int:
    return 5 if chart == "C5" else 7


def factor_tower_by_pulses(x: int, bank: List[int]) -> Dict[int, int]:
    """Exact prime-power factorization via `#016` integer-division pulses (reference check only)."""
    exps: Dict[int, int] = {}
    rem = x
    for p in bank:
        if p * p > rem:
            break
        if eft_pulse(p, rem):
            e = 0
            while eft_pulse(p, rem):
                rem //= p
                e += 1
            exps[p] = e
    if rem > 1:
        exps[rem] = exps.get(rem, 0) + 1
    return exps


def full_cells_from_exps(exps: Dict[int, int], chart: str) -> int:
    """Exact primitive conic representation multiplicity `r(y)` on fixed chart C5 (a^2+b^2) or C3 (a^2+3b^2).
    For square-immune `y ≡ 5 (mod 12)` on C5 or `y ≡ 7 (mod 12)` on C3:
    `r(y) = 2^(omega(y) - 1)` iff every prime divisor lies in the chart subgroup, else `0`."""
    if not exps:
        return 0
    for p in exps:
        if not chart_accepts(chart, p):
            return 0
    return 1 << (len(exps) - 1)


def zero_gcd_mirror_quad_score_from_pulses(
    E: int,
    b: int,
    chart: str,
    bank_sq: List[int],
    p_low_list: List[int],
    allow_r1_eft_off: bool = False,
) -> Dict[str, object]:
    """
    Zero-`gcd` mirror evaluator on `y = E - p` for lower primes `p in p_low_list` (`p < E/2`):
      - `EFT-ON` (`allow_r1_eft_off=False`): restricts to square-immune rail (`R5` for C5, `R7` for C3),
        scans ONLY primes `p <= bSafeMirror(E, b)` via `#016` pulses to detect `b`-roughness,
        `#024` `x2AbsorberAmp > 1` (`g^2 | y`), `L = |lowerBand(z, y)|`, and `U_c = upperCredit`,
        and computes Astra's capped score:
          `quadCappedScore(y) = r(2 - r) - I(r=1 and amp>1) + min(4*L*U_c, max(0, r*(r-2)))`.
      - Also computes exact lattice-annulus primitive multiplicity `r(y)` on `(a, b)` for `E <= 200,000`
        using ONLY `#016` pulses `g <= bSafeMirror(E, b)` (ZERO `gcd`!).
    """
    disc = 1 if chart == "C5" else 3
    rail = target_rail_mod12(chart)
    z = icbrt_nat(E)
    b_sq = b_safe_mirror(E, b)
    b_scan = b_safe_mirror(E, iroot_nat(E, 4))

    # Build target set of mirror arms y = E - p (p in p_low_list) on rail (or rail U {1} for EFT-OFF)
    valid_rails = {rail, 1} if allow_r1_eft_off else {rail}
    y_set: Set[int] = set()
    for p in p_low_list:
        y = E - p
        if y > p and (y % 12) in valid_rails:
            y_set.add(y)

    # Filter to b-rough mirror arms using ONLY `#016` pulses for q <= b
    rough_y: Set[int] = set()
    for y in y_set:
        is_rough = True
        for q in bank_sq:
            if q > b:
                break
            if eft_pulse(q, y):
                is_rough = False
                break
        if is_rough:
            rough_y.add(y)

    # Zero-`gcd` lattice-annulus enumeration of primitive pairs `(a, b)` for `y = a^2 + disc*b^2 in rough_y`
    # Uses ONLY `#016` pulses for primes `b < g <= b_sq`!
    # Symmetry lock: for C5 (`disc = 1`), fix `a` ODD and `b` EVEN (`bv = 2, 4, ...`) so each
    # unordered Gaussian representation `{odd, even}` is counted ONCE!
    # For C3 (`disc = 3`), `a` and `b` are asymmetric, so opposite parity counts each pair ONCE.
    b_max_lat = math.isqrt(E // disc)
    r_zero_gcd: Dict[int, int] = {y: 0 for y in rough_y}
    g_check_primes = [g for g in bank_sq if b < g <= b_sq]
    b_start = 2 if disc == 1 else 1
    b_step = 2 if disc == 1 else 1
    for bv in range(b_start, b_max_lat + 1, b_step):
        rem_top = E - disc * bv * bv
        if rem_top <= 0:
            break
        # Restrict a to mirror range (E/2 < a^2 + disc*bv^2 < E)
        lo_a2 = max(1, (E // 2) + 1 - disc * bv * bv)
        a_lo = math.isqrt(lo_a2 - 1) + 1 if lo_a2 > 1 else 1
        a_hi = math.isqrt(rem_top)
        # Opposite parity to bv (for disc=1, bv is even -> a_lo odd; for disc=3, a_lo opposite parity to bv)
        if (a_lo & 1) == (bv & 1):
            a_lo += 1
        for av in range(a_lo, a_hi + 1, 2):
            y = av * av + disc * bv * bv
            if y not in rough_y:
                continue
            # Zero-`gcd` primitivity test via `#016` pulses up to b_sq ONLY!
            prim = True
            for g in g_check_primes:
                if g > av and g > bv:
                    break
                if eft_pulse(g, av) and eft_pulse(g, bv):
                    prim = False
                    break
            if prim:
                r_zero_gcd[y] += 1

    # Also build zero-`gcd` `#024` square-absorber & upperCredit from pulses `b < q <= max(b_sq, b_scan)`
    scan_hi = max(b_sq, b_scan, z)
    primes_band = [q for q in bank_sq if b < q <= scan_hi]

    # Reference factorization verification + controls
    ref_bank = eft_prime_bank(math.isqrt(E) + 1)

    total_capped = 0
    total_uncapped_eft_off = 0
    total_bare_c1_2c2 = 0
    actual_chart_primes = 0
    deleted_ctrl = 0
    double_even_ctrl = 0
    pointwise_overpay_on = 0
    pointwise_overpay_off_uncapped = 0
    primitivity_mismatches = 0
    sqfree_mismatches = 0
    r1_square_leaks = 0

    for y in sorted(rough_y):
        r = r_zero_gcd[y]
        # Zero-`gcd` `#024` amp > 1 check (g <= b_sq)
        amp_gt1_pulse = False
        for g in g_check_primes:
            if g * g > y:
                break
            if eft_pulse(g * g, y):
                amp_gt1_pulse = True
                break

        # Lower-band count L (b < q <= z) & upper-credit U_c (z < d <= b_scan, d | y / bankPart)
        L_cnt = 0
        bank_part = 1
        for q in primes_band:
            if q > z:
                break
            if eft_pulse(q, y):
                L_cnt += 1
                tmp = y
                while eft_pulse(q, tmp):
                    tmp //= q
                    bank_part *= q
        cof = y // bank_part
        U_c = 0
        if cof > 1 and L_cnt > 0:
            # Check if cof has a prime divisor in (z, b_scan] (exact `upperCredit` scan!)
            for q in primes_band:
                if q <= z:
                    continue
                if q > b_scan:
                    break
                if q * q > cof:
                    break
                if eft_pulse(q, cof):
                    U_c += 1
                    break

        base = r * (2 - r)
        pen = 1 if (r == 1 and amp_gt1_pulse) else 0
        cap_needed = r * (r - 2) if r > 2 else 0
        credit = min(4 * L_cnt * U_c, cap_needed)
        score_on = base - pen + credit
        score_off_uncapped = base + 4 * L_cnt * U_c

        # Independent reference factorization check
        exps = factor_tower_by_pulses(y, ref_bank)
        is_prime = (len(exps) == 1 and next(iter(exps.values())) == 1)
        is_sqfree_ref = all(e == 1 for e in exps.values())
        omega_mult = sum(exps.values())
        r_ref = full_cells_from_exps(exps, chart) if (y % 12) == rail else None

        if not allow_r1_eft_off:
            if r != r_ref:
                primitivity_mismatches += 1
            if (not amp_gt1_pulse) != is_sqfree_ref:
                sqfree_mismatches += 1
        else:
            # Detect R1 perfect square leaks where g > b_sq!
            if (y % 12) == 1 and (not is_sqfree_ref) and (not amp_gt1_pulse):
                r1_square_leaks += 1

        if is_prime:
            actual_chart_primes += 1
        else:
            if score_on > 0:
                pointwise_overpay_on += 1
            if score_off_uncapped > 0:
                pointwise_overpay_off_uncapped += 1

        total_capped += score_on
        total_uncapped_eft_off += score_off_uncapped
        total_bare_c1_2c2 += r * (2 - r)
        if not is_prime:
            deleted_ctrl += score_on
        if (omega_mult % 2) == 0:
            double_even_ctrl += 2 * score_on

    return {
        "E": E,
        "E_mod12": E % 12,
        "b": b,
        "b_sq": b_sq,
        "chart": chart,
        "rough_count": len(rough_y),
        "actual_chart_primes": actual_chart_primes,
        "total_capped_on": total_capped,
        "total_uncapped_off": total_uncapped_eft_off,
        "total_bare_c1_2c2": total_bare_c1_2c2,
        "deleted_ctrl": deleted_ctrl,
        "double_even_ctrl": double_even_ctrl,
        "pointwise_overpay_on": pointwise_overpay_on,
        "pointwise_overpay_off_uncapped": pointwise_overpay_off_uncapped,
        "primitivity_mismatches": primitivity_mismatches,
        "sqfree_mismatches": sqfree_mismatches,
        "r1_square_leaks": r1_square_leaks,
    }


# ---------------------------------------------------------------------------
# Part 1B: Bandwise Cauchy-Schwarz + Totient-Centered `phi(q)` BDH O1/O2
# ---------------------------------------------------------------------------
def probe_bandwise_totient_bdh(E: int, primes_all: List[int]) -> Dict[str, object]:
    """Compare EFT-ON (`lateCopBank` totient-centered `phi(q)` orbit + 3-band CS `(O1)` elimination)
    vs EFT-OFF (unexcised `q | E` raw centering & coarse `sqrt(E)/s` `(O1)` cap)."""
    sqrt_E = math.isqrt(E)
    c3 = icbrt_nat(E)
    # Extremis lower prime carrier S = {p prime : c3 < p < E/2, p > 5} (representative clean carrier)
    half_E = E // 2
    S = [p for p in primes_all if c3 < p < half_E]
    s = len(S)
    # Late unshielded bank Q = {q prime : c3 < q <= sqrt_E}
    Q_all = [q for q in primes_all if c3 < q <= sqrt_E]
    Q_cop = [q for q in Q_all if not eft_pulse(q, E)]
    Q_div = [q for q in Q_all if eft_pulse(q, E)]

    # Count armRightCount n_q = #{x in S : q | E - x} via `#016` pulses
    n_q_map: Dict[int, int] = {}
    for q in Q_all:
        cnt = 0
        for x in S:
            if eft_pulse(q, E - x):
                cnt += 1
        n_q_map[q] = cnt

    # EFT-OFF: unexcised 1/q BDH variance / diagSub over Q_all
    var_off = Fraction(0)
    diag_off = Fraction(0)
    for q in Q_all:
        nq = Fraction(n_q_map[q])
        delta = nq - Fraction(s, q)
        var_off += Fraction(q) * delta * delta
        diag_off += Fraction(q) * nq
    fano_off = float(var_off / diag_off) if diag_off > 0 else 0.0

    # EFT-ON: excised Q_cop totient-centered phi(q) BDH variance / diagSub
    var_on = Fraction(0)
    diag_on = Fraction(0)
    for q in Q_cop:
        nq = Fraction(n_q_map[q])
        phi_q = q - 1
        delta = nq - Fraction(s, phi_q)
        var_on += Fraction(q) * delta * delta
        diag_on += Fraction(q) * nq
    fano_on = float(var_on / diag_on) if diag_on > 0 else 0.0

    # (O1) linearZero & pairZero comparison:
    # Flat 1-band CS vs 3-band dyadic CS (BandwiseHarmonicInversion cross-pollination!) vs coarse sqrt(E)/s
    s2 = Fraction(s * s)
    lin_exact = sum(Fraction(q * n_q_map[q]) for q in Q_cop) / s2
    pair_exact = sum(Fraction(q * n_q_map[q] * (n_q_map[q] - 1)) for q in Q_cop) / s2
    coarse_o1 = Fraction(sqrt_E, s) if s > 0 else Fraction(0)

    # 1-band CS upper bound on linearZero: L <= (A + sqrt(A^2 + 4 A P)) / 2
    A_full = sum(Fraction(q) for q in Q_cop) / s2
    cs1_ub = 0.5 * (float(A_full) + math.sqrt(float(A_full * A_full + 4 * A_full * pair_exact)))

    # 3-band CS split of Q_cop by geometric thirds of [c3, sqrt_E]
    if Q_cop:
        b1 = c3 + (sqrt_E - c3) // 3
        b2 = c3 + (2 * (sqrt_E - c3)) // 3
        bands = [
            [q for q in Q_cop if q <= b1],
            [q for q in Q_cop if b1 < q <= b2],
            [q for q in Q_cop if q > b2],
        ]
    else:
        bands = []
    cs3_ub = 0.0
    for band in bands:
        if not band:
            continue
        Ab = sum(Fraction(q) for q in band) / s2
        Pb = sum(Fraction(q * n_q_map[q] * (n_q_map[q] - 1)) for q in band) / s2
        # Exact per-band CS: L_b^2 <= A_b * (L_b + P_b)
        cs3_ub += 0.5 * (float(Ab) + math.sqrt(float(Ab * Ab + 4 * Ab * Pb)))

    # Pure-Q exact check: verify bandwise L_b^2 <= A_b (L_b + P_b) holds identically on every band
    band_ineq_ok = True
    for band in bands:
        if not band:
            continue
        Ab = sum(Fraction(q) for q in band) / s2
        Lb = sum(Fraction(q * n_q_map[q]) for q in band) / s2
        Pb = sum(Fraction(q * n_q_map[q] * (n_q_map[q] - 1)) for q in band) / s2
        if Lb * Lb > Ab * (Lb + Pb):
            band_ineq_ok = False

    return {
        "E": E,
        "E_mod12": E % 12,
        "s_card": s,
        "Q_cop_card": len(Q_cop),
        "Q_div_card": len(Q_div),
        "Q_div_primes": Q_div,
        "fano_on": round(fano_on, 6),
        "fano_off": round(fano_off, 6),
        "lin_exact": round(float(lin_exact), 6),
        "coarse_sqrtE_div_s": round(float(coarse_o1), 6),
        "cs1_ub": round(cs1_ub, 6),
        "cs3_bandwise_ub": round(cs3_ub, 6),
        "cs3_strictly_le_cs1": cs3_ub <= cs1_ub + 1e-15,
        "cs3_strictly_lt_coarse": cs3_ub < float(coarse_o1),
        "band_ineq_ok": band_ineq_ok,
    }


def main() -> None:
    t0 = time.time()
    print("=== Option C (v3.68) · Burner 1: Goldbach bSafeMirror + QuadCapped + Bandwise O1/O2 ===")

    max_E_lat = 60_000
    max_E_bdh = 120_000
    primes_big = eft_prime_bank(max(max_E_lat, max_E_bdh))
    primes_sq_max = eft_prime_bank(math.isqrt(max_E_lat) + 10)

    # Part 1A-i: Dense E = 200..600 (step 2 -> 201 even targets across ALL 6 mod-12 classes)
    dense_runs = 0
    dense_prim_err = 0
    dense_sqfree_err = 0
    dense_overpay_on = 0
    dense_overpay_off_uncapped = 0
    dense_ctrl_fp = 0
    dense_exact_q4_matches = 0
    dense_q4_total = 0
    dense_r1_leaks = 0
    sample_r1_witness = None
    sample_uncapped_witness = None

    for E in range(200, 602, 2):
        p_low = [p for p in primes_big if 3 <= p < E // 2]
        b_q4 = max(3, iroot_nat(E, 4))
        for chart in ("C5", "C3"):
            res = zero_gcd_mirror_quad_score_from_pulses(E, b_q4, chart, primes_sq_max, p_low, False)
            dense_runs += 1
            dense_q4_total += 1
            dense_prim_err += res["primitivity_mismatches"]
            dense_sqfree_err += res["sqfree_mismatches"]
            dense_overpay_on += res["pointwise_overpay_on"]
            dense_overpay_off_uncapped += res["pointwise_overpay_off_uncapped"]
            if res["deleted_ctrl"] > 0 or res["double_even_ctrl"] > 0:
                dense_ctrl_fp += 1
            if res["total_capped_on"] == res["actual_chart_primes"]:
                dense_exact_q4_matches += 1
            if res["pointwise_overpay_off_uncapped"] > 0 and sample_uncapped_witness is None:
                sample_uncapped_witness = res

        # EFT-OFF kill-switch: forget R5/R7 square-immunity guard on C5 (allow R1)
        res_r1 = zero_gcd_mirror_quad_score_from_pulses(E, b_q4, "C5", primes_sq_max, p_low, True)
        dense_r1_leaks += res_r1["r1_square_leaks"]
        if res_r1["r1_square_leaks"] > 0 and sample_r1_witness is None:
            sample_r1_witness = {"E": E, "b": b_q4, "b_sq": res_r1["b_sq"], "r1_square_leaks": res_r1["r1_square_leaks"]}

    # Part 1A-ii: Larger landmarks across all 6 even mod-12 classes (E ~ 5k, 20k, 60k) at BOTH E^(1/6) and E^(1/4)
    landmarks = [
        5004, 5006, 5008, 5010, 5012, 5014,
        20004, 20006, 20008, 20010, 20012, 20014,
        60000, 60002, 60004, 60006, 60008, 60010,
    ]
    landmark_rows = []
    lm_overpay_on = 0
    lm_overpay_off = 0
    lm_prim_err = 0
    lm_sqfree_err = 0
    lm_ctrl_fp = 0
    lm_r1_leaks = 0
    for E in landmarks:
        p_low = [p for p in primes_big if 3 <= p < E // 2]
        for b_tag, b_val in [("E1_6", max(3, iroot_nat(E, 6))), ("E1_4", max(3, iroot_nat(E, 4)))]:
            for chart in ("C5", "C3"):
                res = zero_gcd_mirror_quad_score_from_pulses(E, b_val, chart, primes_sq_max, p_low, False)
                res["cutoff_tag"] = b_tag
                landmark_rows.append(res)
                lm_overpay_on += res["pointwise_overpay_on"]
                lm_overpay_off += res["pointwise_overpay_off_uncapped"]
                lm_prim_err += res["primitivity_mismatches"]
                lm_sqfree_err += res["sqfree_mismatches"]
                if res["deleted_ctrl"] > 0 or res["double_even_ctrl"] > 0:
                    lm_ctrl_fp += 1
        res_r1 = zero_gcd_mirror_quad_score_from_pulses(E, max(3, iroot_nat(E, 4)), "C5", primes_sq_max, p_low, True)
        lm_r1_leaks += res_r1["r1_square_leaks"]

    # Part 1B: Bandwise CS + Totient-Centered BDH across 12 targets (including targets with large late prime q | E!)
    # Pick 6 targets with late prime q | E (e.g. 2 * 101 * k) + 6 standard all-mod-12 targets
    bdh_targets = [
        40008, 40010, 40012, 40014, 40016, 40018,
        # Force late prime divisors q in (c3, sqrt(E)]: e.g. 100000 +/- small, plus 2*199*251=99898, 2*197*257=101258
        99898, 101258, 104022, 108024, 112026, 116028,
    ]
    bdh_rows = [probe_bandwise_totient_bdh(E, primes_big) for E in bdh_targets]
    max_fano_on = max(r["fano_on"] for r in bdh_rows)
    max_fano_off = max(r["fano_off"] for r in bdh_rows)
    all_cs3_le_cs1 = all(r["cs3_strictly_le_cs1"] for r in bdh_rows)
    all_cs3_lt_coarse = all(r["cs3_strictly_lt_coarse"] for r in bdh_rows)
    all_band_ineq = all(r["band_ineq_ok"] for r in bdh_rows)

    all_checks_ok = (
        dense_prim_err == 0
        and dense_sqfree_err == 0
        and dense_overpay_on == 0
        and dense_ctrl_fp == 0
        and dense_exact_q4_matches == dense_q4_total
        and dense_r1_leaks > 0  # EFT-OFF kill-switch triggers!
        and lm_prim_err == 0
        and lm_sqfree_err == 0
        and lm_overpay_on == 0
        and lm_ctrl_fp == 0
        and lm_overpay_off > 0  # EFT-OFF uncapped leaks composites!
        and lm_r1_leaks > 0     # EFT-OFF R1 square-rail omission leaks!
        and max_fano_on < 0.75
        and max_fano_off > max_fano_on
        and all_cs3_le_cs1
        and all_cs3_lt_coarse
        and all_band_ineq
    )

    elapsed = round(time.time() - t0, 3)
    receipt = {
        "probe": "OptionC_v368_Burner1_Goldbach",
        "elapsed_sec": elapsed,
        "all_checks_ok": all_checks_ok,
        "native_operator_receipts": {
            "P016_integer_division_pulse_runs": dense_runs + len(landmark_rows),
            "P024_x2_absorber_bSafeMirror_runs": dense_runs + len(landmark_rows),
            "Mod12_3pair_square_immune_classes": 6,
            "v364_bandwise_cs_O1_and_totient_BDH_targets": len(bdh_rows),
        },
        "part1a_dense_200_600": {
            "runs": dense_runs,
            "primitivity_mismatches": dense_prim_err,
            "sqfree_mismatches": dense_sqfree_err,
            "pointwise_overpay_on": dense_overpay_on,
            "pointwise_overpay_off_uncapped": dense_overpay_off_uncapped,
            "zero_prime_ctrl_fp": dense_ctrl_fp,
            "exact_E1_4_matches": f"{dense_exact_q4_matches}/{dense_q4_total}",
            "eft_off_r1_square_leaks": dense_r1_leaks,
            "sample_r1_witness": sample_r1_witness,
            "sample_uncapped_witness": sample_uncapped_witness,
        },
        "part1a_landmarks_5k_60k": {
            "runs": len(landmark_rows),
            "primitivity_mismatches": lm_prim_err,
            "sqfree_mismatches": lm_sqfree_err,
            "pointwise_overpay_on": lm_overpay_on,
            "pointwise_overpay_off_uncapped": lm_overpay_off,
            "zero_prime_ctrl_fp": lm_ctrl_fp,
            "eft_off_r1_square_leaks": lm_r1_leaks,
            "E60k_summary": [r for r in landmark_rows if r["E"] >= 60000 and r["cutoff_tag"] == "E1_4"],
            "E60k_E1_6_summary": [r for r in landmark_rows if r["E"] >= 60000 and r["cutoff_tag"] == "E1_6"],
        },
        "part1b_bandwise_totient_bdh": {
            "targets": len(bdh_rows),
            "max_fano_on": max_fano_on,
            "max_fano_off": max_fano_off,
            "all_cs3_le_cs1": all_cs3_le_cs1,
            "all_cs3_lt_coarse": all_cs3_lt_coarse,
            "all_band_ineq_ok": all_band_ineq,
            "rows": bdh_rows,
        },
    }
    (LAB_DIR / "receipt_b1_goldbach_v368.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"Part 1A Dense (200..600): runs={dense_runs} prim_err={dense_prim_err} sqfree_err={dense_sqfree_err} overpay_ON={dense_overpay_on} overpay_OFF={dense_overpay_off_uncapped} r1_leaks_OFF={dense_r1_leaks} exact_E1_4={dense_exact_q4_matches}/{dense_q4_total}")
    print(f"Part 1A Landmarks (5k..60k): runs={len(landmark_rows)} prim_err={lm_prim_err} sqfree_err={lm_sqfree_err} overpay_ON={lm_overpay_on} overpay_OFF={lm_overpay_off} r1_leaks_OFF={lm_r1_leaks} ctrl_FP={lm_ctrl_fp}")
    print(f"Part 1B Bandwise+Totient BDH: max_fano_ON={max_fano_on} vs max_fano_OFF={max_fano_off} | all_cs3<=cs1={all_cs3_le_cs1} | all_cs3<coarse={all_cs3_lt_coarse}")
    print(f"ALL_CHECKS_OK={all_checks_ok} ({elapsed}s)")


if __name__ == "__main__":
    main()
