#!/usr/bin/env python3
"""
Run 10 Worker W3 (R3):
Exact 12-PSK Thue-Morse Polynomial Moment Law, Decode-First chi_3,
Original L(s, chi) Transfer, Whole-Remaining-Tail Bounds, & #150/#151 anchor60 Contrast.

Strictly obeys NFF-LAW-2c and NFF-LAW-2c+ (Astra Peer-Review Producer Rule):
  - Pure Python stdlib (`fractions.Fraction`, integer polynomials, `cmath`/`math` without `math.gcd`).
  - Genuine #016/#020 division-difference pulses `b_pulse_z(v, m) = (m // v) - ((m - 1) // v)`.
  - Live #013 `(t_wave, r_slot, u_cof, rem)` prefix-to-tail Wave-0 -> Wave-t transport
    (`A * t_wave + r_slot == d * u_cof + rem`) across 12/24/48/96 & anchor60/anchor420 waves.
  - Zero banned symbols, zero flat lpf/spf tables, zero 3-arg pow, zero Euclidean loops, zero CSVs.
  - Explicit internal `assert` verification of every moment, order, tail bound, and transfer identity.
  - Byte-identical deterministic `"results"` payload across consecutive fresh runs (`< 180 s`).
"""

from __future__ import annotations

import ast
import cmath
import hashlib
import json
import math
import re
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Dict, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# Receipt Counters (NFF-LAW-2c / NFF-LAW-2c+)
# ---------------------------------------------------------------------------


class NativeOperatorReceipts:
    def __init__(self) -> None:
        self.division_difference_pulse_checks: int = 0
        self.wave_shear_013_witness_checks: int = 0
        self.prefix_to_tail_transport_checks: int = 0
        self.exact_fraction_poly_moment_checks: int = 0
        self.whole_tail_envelope_checks: int = 0
        self.dirichlet_euler_transfer_checks: int = 0
        self.anchor60_pincer_150_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        return {
            "division_difference_pulse_checks": self.division_difference_pulse_checks,
            "wave_shear_013_witness_checks": self.wave_shear_013_witness_checks,
            "prefix_to_tail_transport_checks": self.prefix_to_tail_transport_checks,
            "exact_fraction_poly_moment_checks": self.exact_fraction_poly_moment_checks,
            "whole_tail_envelope_checks": self.whole_tail_envelope_checks,
            "dirichlet_euler_transfer_checks": self.dirichlet_euler_transfer_checks,
            "anchor60_pincer_150_checks": self.anchor60_pincer_150_checks,
        }


# ---------------------------------------------------------------------------
# #016/#020 Division-Difference Pulses & #013 Wave-Shear Transport
# ---------------------------------------------------------------------------


def b_pulse_z(v: int, m: int) -> int:
    """Exact divisibility pulse on Z for v >= 1: 1 iff v | m else 0 (`bPulseZ`)."""
    return (m // v) - ((m - 1) // v)


def verify_wave_shear_013(
    anchor: int,
    t_wave: int,
    r_slot: int,
    d: int,
    u_cof: int,
    rem: int,
    receipts: NativeOperatorReceipts,
) -> None:
    """Verify #013 WaveShearQuotientWitness equality A * t_wave + r_slot == d * u_cof + rem."""
    assert 1 <= anchor
    assert 1 <= d
    assert 0 <= r_slot < anchor
    assert 0 <= rem < d
    n_val = anchor * t_wave + r_slot
    assert n_val == d * u_cof + rem
    if n_val >= 1:
        pulse = b_pulse_z(d, n_val)
        receipts.division_difference_pulse_checks += 1
        assert pulse == (1 if rem == 0 else 0)
    receipts.wave_shear_013_witness_checks += 1


def build_wave0_coprime_slots(
    anchor: int,
    prime_factors: Sequence[int],
    receipts: NativeOperatorReceipts,
) -> List[int]:
    """Construct Wave 0 [1, anchor) coprime slots strictly via b_pulse_z."""
    slots: List[int] = []
    for u in range(1, anchor):
        cop = True
        for p in prime_factors:
            pulse = b_pulse_z(p, u)
            receipts.division_difference_pulse_checks += 1
            if pulse == 1:
                cop = False
                break
        if cop:
            slots.append(u)
    return slots


def chi4_val(n: int) -> int:
    r = n % 4
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def chi3_val(n: int) -> int:
    r = n % 3
    if r == 1:
        return 1
    if r == 2:
        return -1
    return 0


def chi12_val(n: int) -> int:
    return chi4_val(n) * chi3_val(n)


def chi8_star_val(n: int) -> int:
    if b_pulse_z(2, n) == 1:
        return 0
    r = n % 8
    return 1 if r in (1, 7) else -1


def chi8_odd_val(n: int) -> int:
    return chi4_val(n) * chi8_star_val(n)


def chi24_val(n: int) -> int:
    return chi4_val(n) * chi3_val(n) * chi8_star_val(n)


def thue_morse_sign(j: int) -> int:
    """Exact Thue-Morse sign (-1)^{s_2(j)} from binary popcount of j >= 0."""
    return -1 if (j.bit_count() & 1) else 1


def transport_wave_carrier_checks(receipts: NativeOperatorReceipts) -> Dict[str, Any]:
    """
    Freeze Wave 0 [1, A) and transport across Wave Tails t_wave >= 1 on live #013
    `(t_wave, r_slot, u_cof, rem)` carriers for A = 12, 24, 48, 96, 60 (`anchor60`), and 420 (`anchor420`).
    Verifies both #013 coordinate identity and prefix-to-tail counting transport:
      C(a, H + t*D + r) == C(a, H) + t*|R| + C(a + H, r).
    """
    anchor_configs = [
        ("A12", 12, (2, 3), 32, (2, 3, 4, 12)),
        ("A24", 24, (2, 3), 16, (2, 3, 4, 8, 12)),
        ("A48", 48, (2, 3), 8, (2, 3, 4, 8, 12, 16)),
        ("A96", 96, (2, 3), 6, (2, 3, 4, 8, 12, 16)),
        ("A60_anchor60", 60, (2, 3, 5), 25, (2, 3, 4, 5, 12, 60)),
        ("A420_anchor420", 420, (2, 3, 5, 7), 6, (2, 3, 4, 5, 7, 12, 60)),
    ]

    summary_rows: List[Dict[str, Any]] = []
    for label, anc, p_facs, t_max, check_mods in anchor_configs:
        wave0_slots = build_wave0_coprime_slots(anc, p_facs, receipts)
        wave0_set = set(wave0_slots)

        # Prefix indicator on [0, (t_max + 1) * anc) built strictly by transporting Wave 0 slots
        limit_n = (t_max + 1) * anc
        prefix_cum = [0] * (limit_n + 1)
        transported_count = 0
        for t_w in range(0, t_max + 1):
            base = t_w * anc
            for r_slot in range(anc):
                n_val = base + r_slot
                in_slots = r_slot in wave0_set
                prefix_cum[n_val + 1] = prefix_cum[n_val] + (1 if in_slots else 0)
                if in_slots:
                    transported_count += 1
                    for d_mod in check_mods:
                        u_cof = n_val // d_mod
                        rem = n_val % d_mod
                        verify_wave_shear_013(anc, t_w, r_slot, d_mod, u_cof, rem, receipts)

        def count_on(start: int, length: int) -> int:
            return prefix_cum[start + length] - prefix_cum[start]

        # Verify prefix-to-tail transport law: C(a, H + t*D + r) = C(a, H) + t*|R| + C(a + H, r)
        # where H = anc (Wave 0), D = anc, |R| = len(wave0_slots)
        h_len = anc
        d_len = anc
        r_card = len(wave0_slots)
        transport_laws_verified = 0
        for a_start in (0, 1, 5):
            for t_step in range(1, min(t_max - 2, 5) + 1):
                for r_rem in (0, 1, anc // 3, anc // 2, anc - 1):
                    lhs = count_on(a_start, h_len + t_step * d_len + r_rem)
                    rhs = count_on(a_start, h_len) + t_step * r_card + count_on(a_start + h_len, r_rem)
                    assert lhs == rhs
                    receipts.prefix_to_tail_transport_checks += 1
                    transport_laws_verified += 1

        summary_rows.append(
            {
                "label": label,
                "anchor_A": anc,
                "prime_factors": list(p_facs),
                "wave0_coprime_slot_count": r_card,
                "t_max_waves": t_max,
                "transported_addresses": transported_count,
                "prefix_to_tail_laws_verified": transport_laws_verified,
            }
        )

    return {"anchors": summary_rows}


# ---------------------------------------------------------------------------
# Section 2: Exact Symbolic Fraction / Integer Polynomial Moments & Decode-First chi_3
# ---------------------------------------------------------------------------


def poly_mul_exact(p: Sequence[Fraction], q: Sequence[Fraction]) -> List[Fraction]:
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b != 0:
                out[i + j] += a * b
    return out


def poly_eval_exact(p: Sequence[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_deriv_exact(p: Sequence[Fraction]) -> List[Fraction]:
    if len(p) <= 1:
        return [Fraction(0)]
    return [p[k] * k for k in range(1, len(p))]


def vanishing_order_at_one_exact(p: Sequence[Fraction]) -> Tuple[int, Fraction]:
    """
    Exact vanishing order d of polynomial P(x) at x = 1 via exact synthetic division by (x - 1).
    Returns (d, P^(d)(1) / d!) where quotient(1) = P^(d)(1) / d! != 0.
    """
    cur = list(p)
    order = 0
    while cur and poly_eval_exact(cur, Fraction(1)) == 0:
        order += 1
        deg = len(cur) - 1
        if deg == 0:
            return order, Fraction(0)
        q = [Fraction(0)] * deg
        rem = cur[deg]
        for k in range(deg - 1, -1, -1):
            q[k] = rem
            rem = cur[k] + rem
        assert rem == 0
        cur = q
    return order, poly_eval_exact(cur, Fraction(1))


def exact_moments_from_poly(p: Sequence[Fraction], period: int, max_order: int = 5) -> Dict[str, Any]:
    """Compute exact Fraction power moments M_r, falling-factorial F_r = P^(r)(1), Taylor, & centered moments."""
    power_moments: List[Fraction] = []
    for r in range(max_order + 1):
        m_r = Fraction(0)
        for n, w in enumerate(p):
            if w != 0:
                m_r += w * (Fraction(n) ** r)
        power_moments.append(m_r)

    falling_moments: List[Fraction] = []
    taylor_coeffs: List[Fraction] = []
    cur_deriv = list(p)
    fact = 1
    for r in range(max_order + 1):
        if r > 0:
            fact *= r
            cur_deriv = poly_deriv_exact(cur_deriv)
        val = poly_eval_exact(cur_deriv, Fraction(1))
        falling_moments.append(val)
        taylor_coeffs.append(val / fact)

    centered_moments: List[Fraction] = []
    for r in range(max_order + 1):
        c_r = Fraction(0)
        for n, w in enumerate(p):
            if w != 0:
                c_r += w * (Fraction(2 * n - period) ** r)
        centered_moments.append(c_r)

    return {
        "power_moments_M0_to_M5": [str(v) for v in power_moments],
        "power_moments_int": [int(v) for v in power_moments],
        "falling_factorial_moments_F0_to_F5": [str(v) for v in falling_moments],
        "taylor_at_1_F_over_fact": [str(v) for v in taylor_coeffs],
        "centered_moments_2n_minus_L": [int(v) for v in centered_moments],
        "_power_raw": power_moments,
        "_falling_raw": falling_moments,
    }


def make_1_minus_x_pow(exp_k: int, sign_plus: bool = False) -> List[Fraction]:
    out = [Fraction(0)] * (exp_k + 1)
    out[0] = Fraction(1)
    out[exp_k] = Fraction(1) if sign_plus else Fraction(-1)
    return out


def verify_12psk_polynomial_moment_law(receipts: NativeOperatorReceipts) -> Dict[str, Any]:
    """
    Symbolically verify exact 12-PSK rail polynomials on {1, 5, 7, 11}, Thue-Morse doublings
    (12 -> 24 -> 48 -> 96), and decode-first chi_3 vs post-sign h^2 = 1 bug.
    """
    # Base 4 coprime rails via b_pulse_z
    slots_12 = build_wave0_coprime_slots(12, (2, 3), receipts)
    assert slots_12 == [1, 5, 7, 11]

    # Exact 12-PSK rail signs (removing sqrt(3)/2 from cos and 1/2 from sin)
    # 1 -> (+1, +1), 5 -> (-1, +1), 7 -> (-1, -1), 11 -> (+1, -1)
    rail_cos_sign = {1: 1, 5: -1, 7: -1, 11: 1}
    rail_sin_sign = {1: 1, 5: 1, 7: -1, 11: -1}
    for u in slots_12:
        assert rail_cos_sign[u] == chi12_val(u)
        assert rail_sin_sign[u] == chi4_val(u)
        assert rail_cos_sign[u] * rail_sin_sign[u] == chi3_val(u)

    # Exact factored polynomials:
    # Real (chi_12): x(1 - x^4)(1 - x^6)
    p_x = [Fraction(0), Fraction(1)]
    p_real_factored = poly_mul_exact(
        poly_mul_exact(p_x, make_1_minus_x_pow(4, False)),
        make_1_minus_x_pow(6, False),
    )
    # Imag (chi_4): x(1 + x^4)(1 - x^6)
    p_imag_factored = poly_mul_exact(
        poly_mul_exact(p_x, make_1_minus_x_pow(4, True)),
        make_1_minus_x_pow(6, False),
    )
    # Decoded-first (chi_3): x(1 - x^4)(1 + x^6)
    p_chi3_factored = poly_mul_exact(
        poly_mul_exact(p_x, make_1_minus_x_pow(4, False)),
        make_1_minus_x_pow(6, True),
    )

    # Verify explicit pointwise match to {1, 5, 7, 11}
    for deg_idx in range(12):
        expected_r = Fraction(chi12_val(deg_idx)) if deg_idx in slots_12 else Fraction(0)
        expected_i = Fraction(chi4_val(deg_idx)) if deg_idx in slots_12 else Fraction(0)
        expected_3 = Fraction(chi3_val(deg_idx)) if deg_idx in slots_12 else Fraction(0)
        assert p_real_factored[deg_idx] == expected_r
        assert p_imag_factored[deg_idx] == expected_i
        assert p_chi3_factored[deg_idx] == expected_3
        receipts.exact_fraction_poly_moment_checks += 3

    channel_specs = [
        ("real_chi12", "x(1 - x^4)(1 - x^6)", "sqrt(3)/2", p_real_factored, chi12_val, [2, 3, 4, 5], False),
        ("imag_chi4", "x(1 + x^4)(1 - x^6)", "1/2", p_imag_factored, chi4_val, [1, 2, 3, 4], False),
        ("decoded_first_chi3", "x(1 - x^4)(1 + x^6)", "sqrt(3)/4", p_chi3_factored, chi3_val, [1, 2, 3, 4], False),
        ("post_sign_bug_chi3", "x(1 - x^4)(1 + x^6) * prod(1 + x^{12*2^k})", "sqrt(3)/4", p_chi3_factored, chi3_val, [1, 1, 1, 1], True),
    ]

    channel_results: Dict[str, Any] = {}
    for ch_name, base_formula, scale_const, p_base, chi_fn, expected_orders, is_buggy_h2 in channel_specs:
        levels: List[Dict[str, Any]] = []
        p_cur = list(p_base)
        for k_lvl in range(4):
            n_blocks = 2 ** k_lvl
            n_slots = 12 * n_blocks

            # Build directly from Thue-Morse signs h_j on j = 0 .. n_blocks - 1
            p_direct = [Fraction(0)] * n_slots
            for j_blk in range(n_blocks):
                h_j = thue_morse_sign(j_blk)
                for u in slots_12:
                    if is_buggy_h2:
                        # Bug: multiply (h_j * a_u) * (h_j * b_u) = h_j^2 * a_u * b_u = a_u * b_u
                        w = (h_j * rail_cos_sign[u]) * (h_j * rail_sin_sign[u])
                    else:
                        w = h_j * chi_fn(u)
                    p_direct[12 * j_blk + u] = Fraction(w)

            assert len(p_cur) == n_slots
            assert p_cur == p_direct
            receipts.exact_fraction_poly_moment_checks += 1

            d_order, quot_at_one = vanishing_order_at_one_exact(p_cur)
            assert d_order == expected_orders[k_lvl]
            assert quot_at_one != 0
            receipts.exact_fraction_poly_moment_checks += 1

            m_data = exact_moments_from_poly(p_cur, n_slots, max_order=5)
            p_raw = m_data.pop("_power_raw")
            f_raw = m_data.pop("_falling_raw")

            # Assert vanishing of power & falling-factorial moments 0 .. d_order - 1
            for r in range(d_order):
                if r <= 5:
                    assert p_raw[r] == 0
                    assert f_raw[r] == 0
                    receipts.exact_fraction_poly_moment_checks += 1
            if d_order <= 5:
                assert p_raw[d_order] != 0
                assert f_raw[d_order] == p_raw[d_order]  # first nonzero falling & power moment coincide!
                receipts.exact_fraction_poly_moment_checks += 1

            # Specific checks against Astra's Run10Review values
            if ch_name == "imag_chi4" and n_slots == 24:
                assert m_data["power_moments_int"][:3] == [0, 0, 288]
                # Unscaled complex moment = (1/2) * 288 * i = 144i
                assert m_data["power_moments_int"][2] // 2 == 144
            if ch_name == "real_chi12" and n_slots == 48:
                assert m_data["power_moments_int"][:4] == [0, 0, 0, 0]
            if ch_name == "post_sign_bug_chi3":
                expected_m1 = -8 * n_blocks
                assert m_data["power_moments_int"][0] == 0
                assert m_data["power_moments_int"][1] == expected_m1

            levels.append(
                {
                    "k_level": k_lvl,
                    "n_blocks": n_blocks,
                    "n_slots": n_slots,
                    "vanishing_order_d": d_order,
                    "whole_block_summable_re_gt": 1 - d_order,
                    "quotient_at_one": str(quot_at_one),
                    "abs_weight_sum_L1": int(sum(abs(int(c)) for c in p_cur)),
                    "moments": m_data,
                }
            )

            if k_lvl < 3:
                fac = make_1_minus_x_pow(n_slots, sign_plus=is_buggy_h2)
                p_cur = poly_mul_exact(p_cur, fac)

        channel_results[ch_name] = {
            "base_polynomial": base_formula,
            "removed_scale_constant": scale_const,
            "vanishing_orders_12_24_48_96": [lv["vanishing_order_d"] for lv in levels],
            "levels": levels,
        }

    # Also verify anchor60 and anchor420 exact Fraction octupole moments for chi4 and chi3
    anchor_moments: Dict[str, Any] = {}
    for anc, p_facs in ((60, (2, 3, 5)), (420, (2, 3, 5, 7))):
        slots = build_wave0_coprime_slots(anc, p_facs, receipts)
        for ch_lbl, fn in (("chi4", chi4_val), ("chi3", chi3_val), ("chi12", chi12_val)):
            p_anc = [Fraction(0)] * anc
            for u in slots:
                p_anc[u] = Fraction(fn(u))
            d_ord, q_one = vanishing_order_at_one_exact(p_anc)
            m_dat = exact_moments_from_poly(p_anc, anc, max_order=5)
            m_dat.pop("_power_raw")
            m_dat.pop("_falling_raw")
            if ch_lbl == "chi4":
                assert d_ord == 3  # M_0 = M_1 = M_2 = 0 (octupole, Re(s) > -2)
            if ch_lbl == "chi3" and anc == 420:
                assert d_ord == 3  # 7 | 420 => 1 - chi3(7) = 0 => M_1 = 0 too!
            if ch_lbl == "chi12":
                assert d_ord == 2
            receipts.exact_fraction_poly_moment_checks += 1
            anchor_moments[f"A{anc}_{ch_lbl}"] = {
                "anchor_A": anc,
                "coprime_slots": len(slots),
                "vanishing_order_d": d_ord,
                "whole_block_summable_re_gt": 1 - d_ord,
                "moments": m_dat,
            }

    return {
        "channels": channel_results,
        "euler_anchor_moments": anchor_moments,
    }


# ---------------------------------------------------------------------------
# Section 3: Whole-Remaining-Tail Upper Bounds C(s, d) B_0^{-Re(s) - d + 1}
# ---------------------------------------------------------------------------


def build_block_weights(n_blocks: int, chi_fn: Callable[[int], int]) -> List[Tuple[int, int]]:
    """Return list of (u, weight) for 0 < u < 12 * n_blocks using Thue-Morse signs."""
    out: List[Tuple[int, int]] = []
    for j_blk in range(n_blocks):
        h_j = thue_morse_sign(j_blk)
        base = 12 * j_blk
        for u in (1, 5, 7, 11):
            out.append((base + u, h_j * chi_fn(u)))
    return out


def block_value_s_direct(slot_weights: Sequence[Tuple[int, int]], block_start_b: int, s: complex) -> complex:
    """Direct evaluation sum_u w_u * (B + u)^{-s} (for cross-check & divergent regime)."""
    acc = complex(0.0, 0.0)
    for u, w in slot_weights:
        acc += w * ((block_start_b + u) ** (-s))
    return acc


def block_value_s_stable(
    cent_moments: Sequence[int],
    period_a: int,
    d_order: int,
    block_start_b: int,
    s: complex,
) -> complex:
    """
    Cancellation-free centered block evaluation for T_blk(B; s) using exact vanishing of
    centered moments M_tilde_0 .. M_tilde_{d-1} == 0 around B_mid = B + A/2:
      T_blk(B; s) = B_mid^{-s} * sum_{r=d}^{R_max} binom(-s, r) * M_tilde_r * (2 * B_mid)^{-r}.
    Since |(u - A/2) / B_mid| <= 1/(2m+1) <= 1/3 for all m >= 1, R_max = d + 40 gives < 1e-17 error
    with ZERO catastrophic cancellation even at d = 5, s = -2.5.
    """
    b_mid = float(block_start_b) + 0.5 * float(period_a)
    two_b_mid = 2.0 * b_mid
    b_coeff = complex(1.0, 0.0)
    for r in range(1, d_order):
        b_coeff *= (-s - (r - 1)) / r
    acc = complex(0.0, 0.0)
    for r in range(d_order, len(cent_moments)):
        b_coeff *= (-s - (r - 1)) / r
        m_r = cent_moments[r]
        if m_r != 0:
            acc += b_coeff * m_r * (two_b_mid ** (-r))
    return (b_mid ** (-s)) * acc


def explicit_tail_constant_c_sd(
    slot_weights: Sequence[Tuple[int, int]],
    period_a: int,
    d_order: int,
    s: complex,
) -> Tuple[float, float]:
    """
    Rigorous explicit whole-remaining-tail bound via d-th order Taylor integral remainder on
    (1 + u/B)^{-s} for Re(s) > 1 - d (so Re(s) + d > 1 > 0 => (1 + tau)^{-(Re(s)+d)} <= 1 on [0, 1]):
      |T_blk(B; s)| <= C_blk(s, d) * B^{-(Re(s) + d)}
      C_blk(s, d) = (|s*(s+1)*...*(s+d-1)| / d!) * sum_u |w_u| * u^d
    Summing over B = m * A for m >= m_0 (B_0 = m_0 * A >= A):
      sum_{B >= B_0} |T_blk(B; s)| <= C(s, d) * B_0^{-(Re(s) + d - 1)}
      C(s, d) = (C_blk(s, d) / A) * (1 + 1 / (Re(s) + d - 1)).
    """
    sigma = s.real
    assert sigma + d_order > 1.0
    pochhammer_abs = 1.0
    for k in range(d_order):
        pochhammer_abs *= abs(s + k)
    fact_d = math.factorial(d_order)
    weighted_ud = sum(abs(w) * (u ** d_order) for u, w in slot_weights)
    c_blk = (pochhammer_abs / fact_d) * float(weighted_ud)
    c_tail = (c_blk / float(period_a)) * (1.0 + 1.0 / (sigma + d_order - 1.0))
    return c_blk, c_tail


def verify_whole_tail_bounds(receipts: NativeOperatorReceipts) -> Dict[str, Any]:
    """
    Verify whole-remaining-tail bounds across critical-strip and left-half-plane points
    for 12/24/48/96-slot Thue-Morse blocks and anchor60 chi_4 octupole blocks.
    Also verify divergence when Re(s) <= 1 - d (sharpness of Re(s) > 1 - d).
    """
    test_s_points = [
        ("0.5+14.1347i", complex(0.5, 14.1347)),
        ("0.75+5i", complex(0.75, 5.0)),
        ("-0.5", complex(-0.5, 0.0)),
        ("-1.5", complex(-1.5, 0.0)),
        ("-2.5", complex(-2.5, 0.0)),
    ]

    # Representative convergent channels across all 5 points + anchor60
    configs: List[Tuple[str, int, int, List[Tuple[int, int]]]] = []
    for ch_name, chi_fn, base_d in (
        ("real_chi12", chi12_val, 2),
        ("imag_chi4", chi4_val, 1),
        ("decoded_first_chi3", chi3_val, 1),
    ):
        for k_lvl in range(4):
            n_blk = 2 ** k_lvl
            period = 12 * n_blk
            d_ord = base_d + k_lvl
            configs.append((f"{ch_name}_{period}", period, d_ord, build_block_weights(n_blk, chi_fn)))

    slots_60 = build_wave0_coprime_slots(60, (2, 3, 5), receipts)
    configs.append(("anchor60_chi4", 60, 3, [(u, chi4_val(u)) for u in slots_60]))

    m_num_sum = 2048
    dyadic_m0_list = [1, 2, 4, 8, 16, 32, 64, 128]

    convergent_rows: List[Dict[str, Any]] = []
    divergent_boundary_checks: List[Dict[str, Any]] = []

    for cfg_name, period_a, d_ord, sw in configs:
        r_max_taylor = d_ord + 40
        cent_m = [sum(w * ((2 * u - period_a) ** r) for u, w in sw) for r in range(r_max_taylor + 1)]
        assert all(cent_m[r] == 0 for r in range(d_ord))
        assert cent_m[d_ord] != 0

        for s_lbl, s_val in test_s_points:
            sigma = s_val.real
            if sigma > 1.0 - d_ord:
                c_blk, c_tail = explicit_tail_constant_c_sd(sw, period_a, d_ord, s_val)
                # Precompute cancellation-free block values for m = 1 .. m_num_sum - 1
                blk_vals = [
                    block_value_s_stable(cent_m, period_a, d_ord, m * period_a, s_val)
                    for m in range(1, m_num_sum)
                ]
                # Cross-check m=1 direct vs stable at critical-strip points (no float cancellation)
                if sigma > 0.0:
                    d_chk = block_value_s_direct(sw, period_a, s_val)
                    assert abs(d_chk - blk_vals[0]) <= 1e-11 * max(1.0, abs(blk_vals[0]))

                # Rigorous upper bound on remaining tail m >= m_num_sum
                b_rem = m_num_sum * period_a
                rem_bound = c_tail * (float(b_rem) ** (-(sigma + d_ord - 1.0)))

                # Leading asymptotic estimate of sum_{m >= m_num_sum} |T_blk| for slope accuracy
                b_poch = falling_binom_c(-s_val, d_ord)
                lead_pref = abs(b_poch * cent_m[d_ord]) * ((2.0 * period_a) ** (-d_ord)) * (float(period_a) ** (-sigma))
                asymp_rem = lead_pref * zeta_tail_euler_maclaurin(complex(sigma + d_ord, 0.0), m_num_sum).real

                dyadic_entries: List[Dict[str, Any]] = []
                for m0 in dyadic_m0_list:
                    b0 = m0 * period_a
                    partial_abs = sum(abs(blk_vals[m - 1]) for m in range(m0, m_num_sum))
                    partial_signed = abs(sum(blk_vals[m - 1] for m in range(m0, m_num_sum)))
                    total_abs_upper = partial_abs + rem_bound
                    total_abs_est = partial_abs + asymp_rem
                    envelope = c_tail * (float(b0) ** (-(sigma + d_ord - 1.0)))
                    assert total_abs_upper <= envelope * (1.0 + 1e-12)
                    assert partial_signed <= total_abs_upper
                    receipts.whole_tail_envelope_checks += 1
                    dyadic_entries.append(
                        {
                            "m0": m0,
                            "B0": b0,
                            "empirical_partial_abs_tail": partial_abs,
                            "empirical_abs_tail_est": total_abs_est,
                            "empirical_abs_tail_with_rem_bound": total_abs_upper,
                            "empirical_signed_tail_norm": partial_signed,
                            "explicit_envelope_C_B0_exp": envelope,
                            "ratio_est_to_envelope": total_abs_est / envelope,
                            "ratio_upper_to_envelope": total_abs_upper / envelope,
                        }
                    )

                # Empirical log-log slope between m0=16 and m0=128 using asymptotic tail est
                e_16 = dyadic_entries[4]["empirical_abs_tail_est"]
                e_128 = dyadic_entries[7]["empirical_abs_tail_est"]
                emp_slope = (math.log(e_128) - math.log(e_16)) / math.log(128.0 / 16.0)
                theo_slope = -(sigma + d_ord - 1.0)
                assert abs(emp_slope - theo_slope) < 0.05

                convergent_rows.append(
                    {
                        "channel": cfg_name,
                        "period_A": period_a,
                        "d": d_ord,
                        "s": s_lbl,
                        "exponent_minus_Re_s_d_plus_1": theo_slope,
                        "empirical_dyadic_slope": emp_slope,
                        "C_blk": c_blk,
                        "C_tail": c_tail,
                        "dyadic_tails": dyadic_entries,
                    }
                )
            else:
                # Boundary / divergent regime Re(s) <= 1 - d: verify growth of partial sums!
                s_100 = sum(abs(block_value_s_stable(cent_m, period_a, d_ord, m * period_a, s_val)) for m in range(1, 101))
                s_400 = sum(abs(block_value_s_stable(cent_m, period_a, d_ord, m * period_a, s_val)) for m in range(1, 401))
                assert s_400 > 2.0 * s_100
                receipts.whole_tail_envelope_checks += 1
                divergent_boundary_checks.append(
                    {
                        "channel": cfg_name,
                        "period_A": period_a,
                        "d": d_ord,
                        "s": s_lbl,
                        "re_s_le_1_minus_d": True,
                        "partial_abs_sum_1_to_100": s_100,
                        "partial_abs_sum_1_to_400": s_400,
                        "growth_ratio_400_over_100": s_400 / s_100,
                    }
                )

    return {
        "convergent_tail_bounds_count": len(convergent_rows),
        "divergent_boundary_checks_count": len(divergent_boundary_checks),
        "convergent_tail_bounds": convergent_rows,
        "divergent_boundary_checks": divergent_boundary_checks,
    }


# ---------------------------------------------------------------------------
# Section 4: Original L(s, chi) Transfer, Dyadic Eta, anchor60 #150 Pincers, & R10-GUARD-12PSK1
# ---------------------------------------------------------------------------


def falling_binom_c(alpha: complex, r: int) -> complex:
    res = complex(1.0, 0.0)
    for k in range(r):
        res *= (alpha - k) / (k + 1)
    return res


def zeta_tail_euler_maclaurin(alpha: complex, j_start: int) -> complex:
    """High-precision tail sum_{j >= j_start} j^{-alpha} for Re(alpha) > 1."""
    n_f = float(j_start)
    p0 = n_f ** (-alpha)
    a = alpha
    res = (n_f * p0) / (a - 1.0) + 0.5 * p0
    res += (a / 12.0) * (p0 / n_f)
    res -= (a * (a + 1.0) * (a + 2.0) / 720.0) * (p0 / (n_f ** 3))
    res += (a * (a + 1.0) * (a + 2.0) * (a + 3.0) * (a + 4.0) / 30240.0) * (p0 / (n_f ** 5))
    return res


def eval_periodic_block_series(
    slot_weights: Sequence[Tuple[int, int]],
    period_a: int,
    s: complex,
    j_cut: int = 2000,
) -> complex:
    """Evaluate sum_{j >= 0} sum_u w_u * (j * A + u)^{-s} via direct blocks + exact moment tail."""
    total = complex(0.0, 0.0)
    for j_blk in range(j_cut):
        base = j_blk * period_a
        for u, w in slot_weights:
            if w != 0:
                total += w * ((base + u) ** (-s))
    for r in range(8):
        m_r = sum(w * (u ** r) for u, w in slot_weights)
        if m_r != 0 and (s.real + r) > 1.0:
            total += falling_binom_c(-s, r) * m_r * (period_a ** (-s - r)) * zeta_tail_euler_maclaurin(s + r, j_cut)
    return total


def eval_original_l_chi(
    chi_fn: Callable[[int], int],
    anchor_a: int,
    prime_factors: Sequence[int],
    s: complex,
    receipts: NativeOperatorReceipts,
    j_cut: int = 2000,
) -> complex:
    """Compute original L(s, chi) from its Euler-filtered coprime block series on anchor_a."""
    slots = build_wave0_coprime_slots(anchor_a, prime_factors, receipts)
    sw = [(u, chi_fn(u)) for u in slots]
    l_filtered = eval_periodic_block_series(sw, anchor_a, s, j_cut=j_cut)
    for p in prime_factors:
        l_filtered /= 1.0 - chi_fn(p) * (p ** (-s))
    return l_filtered


def eval_infinite_thue_morse_series(
    chi_fn: Callable[[int], int],
    s: complex,
    k_group: int = 5,
    m_superblocks: int = 400,
) -> complex:
    """
    Evaluate T_chi^{TM}(s) = sum_{j >= 0} h_j sum_{u in {1,5,7,11}} chi(u) (12j + u)^{-s}
    using exact Thue-Morse self-similarity h_{2^K m + r} = h_m * h_r (superblock size 12 * 2^K).
    Wave-0 superblock (m=0) is evaluated directly; Wave-Tail superblocks (m >= 1) use
    cancellation-free centered Taylor expansion starting at exact vanishing order d_K.
    """
    n_sub = 2 ** k_group
    super_period = 12 * n_sub
    super_sw: List[Tuple[int, int]] = []
    for r in range(n_sub):
        hr = thue_morse_sign(r)
        base = 12 * r
        for u in (1, 5, 7, 11):
            super_sw.append((base + u, hr * chi_fn(u)))

    # Determine vanishing order d_K: 2 + k_group for chi12, 1 + k_group for chi4/chi3
    d_k = k_group + (2 if chi_fn(1) == chi_fn(11) else 1)
    r_max = d_k + 40
    cent_m = [sum(w * ((2 * u - super_period) ** r) for u, w in super_sw) for r in range(r_max + 1)]
    assert all(cent_m[r] == 0 for r in range(d_k))

    # m = 0 (Wave-0 superblock, exact)
    total = block_value_s_direct(super_sw, 0, s)
    # m >= 1 (Wave-Tail superblocks, cancellation-free)
    for m in range(1, m_superblocks):
        hm = thue_morse_sign(m)
        total += hm * block_value_s_stable(cent_m, super_period, d_k, m * super_period, s)
    return total


def complex_pair(z: complex) -> Dict[str, float]:
    return {"re": z.real, "im": z.imag, "abs": abs(z)}


def verify_dirichlet_transfer_and_anchor60(receipts: NativeOperatorReceipts) -> Dict[str, Any]:
    """
    Verify:
      1. Unmodulated 12-slot restriction: L(chi12), (1+3^{-s})L(chi4), (1+2^{-s})L(chi3).
      2. Periodic K=1 (24-slot) character twists: (1-3^{-s})L(chi8_odd), L(chi24), (1+3^{-s})L(chi8_star).
      3. Algebraic non-multiplicativity of K>=2 & infinite Thue-Morse (a(5)^2 != a(25), etc.).
      4. Infinite Thue-Morse T^{TM}(s) vs (1 - 2^{1-s})-style eta factors & dyadic anchors -> R10-GUARD-12PSK1.
      5. #151 anchor60 / #150 RationalPincer exact enclosures inside LighthouseQuadrupoleContinuation.
    """
    slots_12 = build_wave0_coprime_slots(12, (2, 3), receipts)
    slots_24 = build_wave0_coprime_slots(24, (2, 3), receipts)
    slots_60 = build_wave0_coprime_slots(60, (2, 3, 5), receipts)
    slots_420 = build_wave0_coprime_slots(420, (2, 3, 5, 7), receipts)

    s_strip_points = [
        ("0.75", complex(0.75, 0.0)),
        ("0.75+5i", complex(0.75, 5.0)),
        ("0.5+14.1347i", complex(0.5, 14.1347)),
    ]

    # 1 & 2 & 4: Compare unmodulated 12-slot, K=1 periodic 24-slot, and infinite Thue-Morse
    transfer_rows: List[Dict[str, Any]] = []
    tm_ratios_chi12: List[complex] = []
    tm_ratios_chi4: List[complex] = []
    tm_ratios_chi3: List[complex] = []

    for s_lbl, s_val in s_strip_points:
        l_chi4 = eval_original_l_chi(chi4_val, 60, (2, 3, 5), s_val, receipts)
        l_chi3 = eval_original_l_chi(chi3_val, 420, (2, 3, 5, 7), s_val, receipts)
        l_chi12 = eval_original_l_chi(chi12_val, 60, (2, 3, 5), s_val, receipts)

        # Unmodulated 12-slot coprime series
        d0_12 = eval_periodic_block_series([(u, chi12_val(u)) for u in slots_12], 12, s_val)
        d0_4 = eval_periodic_block_series([(u, chi4_val(u)) for u in slots_12], 12, s_val)
        d0_3 = eval_periodic_block_series([(u, chi3_val(u)) for u in slots_12], 12, s_val)

        err_d0_12 = abs(d0_12 - l_chi12)
        err_d0_4 = abs(d0_4 - (1.0 + 3.0 ** (-s_val)) * l_chi4)
        err_d0_3 = abs(d0_3 - (1.0 + 2.0 ** (-s_val)) * l_chi3)
        assert err_d0_12 < 1e-11
        assert err_d0_4 < 1e-11
        assert err_d0_3 < 1e-11
        receipts.dirichlet_euler_transfer_checks += 3

        # Periodic K=1 (24-slot [+1, -1]) character twists: (-1)^j = chi3(n) * chi8_star(n)
        sw1_12 = [(u, chi12_val(u)) for u in slots_12] + [(12 + u, -chi12_val(u)) for u in slots_12]
        sw1_4 = [(u, chi4_val(u)) for u in slots_12] + [(12 + u, -chi4_val(u)) for u in slots_12]
        sw1_3 = [(u, chi3_val(u)) for u in slots_12] + [(12 + u, -chi3_val(u)) for u in slots_12]

        d1_12 = eval_periodic_block_series(sw1_12, 24, s_val)
        d1_4 = eval_periodic_block_series(sw1_4, 24, s_val)
        d1_3 = eval_periodic_block_series(sw1_3, 24, s_val)

        l_8odd = eval_original_l_chi(chi8_odd_val, 24, (2, 3), s_val, receipts)
        l_24 = eval_original_l_chi(chi24_val, 24, (2, 3), s_val, receipts)
        l_8star = eval_original_l_chi(chi8_star_val, 24, (2, 3), s_val, receipts)

        err_d1_12 = abs(d1_12 - (1.0 - 3.0 ** (-s_val)) * l_8odd)
        err_d1_4 = abs(d1_4 - l_24)
        err_d1_3 = abs(d1_3 - (1.0 + 3.0 ** (-s_val)) * l_8star)
        assert err_d1_12 < 1e-11
        assert err_d1_4 < 1e-11
        assert err_d1_3 < 1e-11
        receipts.dirichlet_euler_transfer_checks += 3

        # Pointwise Dirichlet eta twist on chi3: sum (-1)^{n-1} chi3(n) n^{-s} = (1 + 2^{1-s}) L(s, chi3)
        sw_eta3 = [(u, ((-1) ** (u - 1)) * chi3_val(u)) for u in range(1, 24) if b_pulse_z(3, u) == 0]
        # Period is 6 for (-1)^{n-1} chi3(n); use period 24 which is a multiple of 6
        eta_chi3 = eval_periodic_block_series(sw_eta3, 24, s_val)
        err_eta3 = abs(eta_chi3 - (1.0 + 2.0 ** (1.0 - s_val)) * l_chi3)
        assert err_eta3 < 1e-11
        receipts.dirichlet_euler_transfer_checks += 1

        # Infinite Thue-Morse series T^{TM}(s)
        tm_12 = eval_infinite_thue_morse_series(chi12_val, s_val)
        tm_4 = eval_infinite_thue_morse_series(chi4_val, s_val)
        tm_3 = eval_infinite_thue_morse_series(chi3_val, s_val)

        # Verify 2-adic self-similar functional identity at k_group=5 vs k_group=6
        tm_12_chk = eval_infinite_thue_morse_series(chi12_val, s_val, k_group=6, m_superblocks=200)
        assert abs(tm_12 - tm_12_chk) < 1e-12
        receipts.dirichlet_euler_transfer_checks += 1

        eta_factor_minus = 1.0 - 2.0 ** (1.0 - s_val)
        eta_factor_plus = 1.0 + 2.0 ** (1.0 - s_val)
        tm_ratios_chi12.append(tm_12 / d0_12)
        tm_ratios_chi4.append(tm_4 / d0_4)
        tm_ratios_chi3.append(tm_3 / d0_3)

        # Confirm TM series does NOT equal (1 +/- 2^{1-s}) * D0 or L
        assert abs(tm_12 - eta_factor_minus * d0_12) > 0.1
        assert abs(tm_4 - eta_factor_minus * d0_4) > 0.1
        assert abs(tm_3 - eta_factor_plus * d0_3) > 0.1
        receipts.dirichlet_euler_transfer_checks += 3

        transfer_rows.append(
            {
                "s": s_lbl,
                "L_chi12": complex_pair(l_chi12),
                "L_chi4": complex_pair(l_chi4),
                "L_chi3": complex_pair(l_chi3),
                "unmod_12_errors": {
                    "chi12_vs_L": err_d0_12,
                    "chi4_vs_euler3_L": err_d0_4,
                    "chi3_vs_euler2_L": err_d0_3,
                },
                "periodic_24_K1_errors": {
                    "chi12_vs_euler3_L8odd": err_d1_12,
                    "chi4_vs_L24": err_d1_4,
                    "chi3_vs_euler3_L8star": err_d1_3,
                },
                "eta_chi3_vs_1_plus_2_pow_1_minus_s_err": err_eta3,
                "infinite_TM": {
                    "TM_chi12": complex_pair(tm_12),
                    "TM_chi4": complex_pair(tm_4),
                    "TM_chi3": complex_pair(tm_3),
                    "ratio_TM12_over_D0_12": complex_pair(tm_12 / d0_12),
                    "ratio_TM4_over_D0_4": complex_pair(tm_4 / d0_4),
                    "ratio_TM3_over_D0_3": complex_pair(tm_3 / d0_3),
                    "gap_TM12_vs_eta_minus_D0_12": abs(tm_12 - eta_factor_minus * d0_12),
                    "gap_TM4_vs_eta_minus_D0_4": abs(tm_4 - eta_factor_minus * d0_4),
                    "gap_TM3_vs_eta_plus_D0_3": abs(tm_3 - eta_factor_plus * d0_3),
                },
            }
        )

    # Confirm TM/D0 ratios vary strongly with s (non-constant, non-Eulerian)
    assert abs(tm_ratios_chi12[0] - tm_ratios_chi12[1]) > 0.05 and abs(tm_ratios_chi12[0] - tm_ratios_chi12[2]) > 0.2
    assert abs(tm_ratios_chi4[0] - tm_ratios_chi4[1]) > 0.05 and abs(tm_ratios_chi4[0] - tm_ratios_chi4[2]) > 0.2
    assert abs(tm_ratios_chi3[0] - tm_ratios_chi3[1]) > 0.05 and abs(tm_ratios_chi3[0] - tm_ratios_chi3[2]) > 0.2

    # Evaluate infinite TM in the left half-plane (entire continuation verified!)
    tm_left_rows: List[Dict[str, Any]] = []
    for s_lbl, s_val in (("-0.5", complex(-0.5, 0.0)), ("-1.5", complex(-1.5, 0.0)), ("-2.5", complex(-2.5, 0.0))):
        v12_a = eval_infinite_thue_morse_series(chi12_val, s_val, k_group=5, m_superblocks=200)
        v12_b = eval_infinite_thue_morse_series(chi12_val, s_val, k_group=5, m_superblocks=400)
        v4_b = eval_infinite_thue_morse_series(chi4_val, s_val, k_group=5, m_superblocks=400)
        v3_b = eval_infinite_thue_morse_series(chi3_val, s_val, k_group=5, m_superblocks=400)
        assert abs(v12_a - v12_b) < 1e-10
        receipts.dirichlet_euler_transfer_checks += 1
        tm_left_rows.append(
            {
                "s": s_lbl,
                "TM_chi12": v12_b.real,
                "TM_chi4": v4_b.real,
                "TM_chi3": v3_b.real,
                "convergence_diff_200_vs_400_chi12": abs(v12_a - v12_b),
            }
        )

    # 3: Explicit algebraic non-multiplicativity counterexamples for 48-slot periodic & infinite TM
    def tm_coeff(chi_fn: Callable[[int], int], n: int) -> int:
        if b_pulse_z(2, n) == 1 or b_pulse_z(3, n) == 1:
            return 0
        j = n // 12
        u = n % 12
        return thue_morse_sign(j) * chi_fn(u)

    def p48_coeff(chi_fn: Callable[[int], int], n: int) -> int:
        if b_pulse_z(2, n) == 1 or b_pulse_z(3, n) == 1:
            return 0
        j_mod4 = (n // 12) % 4
        h_p48 = (1, -1, -1, 1)[j_mod4]
        return h_p48 * chi_fn(n % 12)

    non_mult_witnesses: List[Dict[str, Any]] = []
    for lbl, coeff_fn in (("infinite_TM", tm_coeff), ("periodic_48_K2", p48_coeff)):
        for ch_lbl, fn in (("chi12", chi12_val), ("chi4", chi4_val), ("chi3", chi3_val)):
            a5 = coeff_fn(fn, 5)
            a25 = coeff_fn(fn, 25)
            a7 = coeff_fn(fn, 7)
            a35 = coeff_fn(fn, 35)
            a13 = coeff_fn(fn, 13)
            a169 = coeff_fn(fn, 169)
            assert a5 * a5 == 1 and a25 == -1 and a5 * a5 != a25
            assert a5 * a7 != a35
            assert a13 * a13 == 1 and a169 == -1 and a13 * a13 != a169
            receipts.dirichlet_euler_transfer_checks += 3
            non_mult_witnesses.append(
                {
                    "transform": lbl,
                    "channel": ch_lbl,
                    "a5": a5,
                    "a25": a25,
                    "a5_sq_ne_a25": True,
                    "a7": a7,
                    "a35": a35,
                    "a5_a7_ne_a35": True,
                    "a13": a13,
                    "a169": a169,
                    "a13_sq_ne_a169": True,
                }
            )

    # Dyadic anchor test (A = 4, 8, 16) with alternating block signs (-1)^j
    dyadic_anchor_tests: List[Dict[str, Any]] = []
    for d_anc in (4, 8, 16):
        # Check multiplicativity of (-1)^{n // d_anc} * chi4(n) on odd n
        def dyad_c(n: int, anc: int = d_anc) -> int:
            return ((-1) ** (n // anc)) * chi4_val(n)

        # At A=4, (-1)^{n//4} * chi4(n) = chi8_star(n) (multiplicative character mod 8!)
        # At A=8, a(3)^2 = +1 while a(9) = (-1)^1 * chi4(9) = -1 (non-multiplicative!)
        # At A=16, a(5)^2 = +1 while a(25) = (-1)^1 * chi4(25) = -1 (non-multiplicative!)
        is_mult_small = all(
            dyad_c(x * y) == dyad_c(x) * dyad_c(y)
            for x in range(1, 20, 2)
            for y in range(1, 20, 2)
        )
        if d_anc == 4:
            assert is_mult_small
        else:
            assert not is_mult_small
        receipts.dirichlet_euler_transfer_checks += 1
        dyadic_anchor_tests.append(
            {
                "dyadic_anchor_A": d_anc,
                "multiplicative_on_odds_lt_20": is_mult_small,
                "note": "equals chi8_star (conductor 8)" if d_anc == 4 else "breaks multiplicativity (non-Eulerian)",
            }
        )

    # 5: #151 anchor60 / #150 RationalPincer exact rational enclosures inside LighthouseQuadrupoleContinuation
    # Verify exact Euler transfer L_A(s, chi4) = prod_{p | A} (1 - chi4(p) p^{-s}) * L(s, chi4)
    # and all c5P4 RationalPincer enclosures from EuclideanAnchorLighthouseCriticalStripBridge.lean:362-420
    s075 = complex(0.75, 0.0)
    l_chi4_075 = eval_original_l_chi(chi4_val, 60, (2, 3, 5), s075, receipts)
    j_cut_p4 = 25

    p4_rows: Dict[int, Dict[str, Any]] = {}
    for anc, p_facs, slots in ((12, (2, 3), slots_12), (60, (2, 3, 5), slots_60), (420, (2, 3, 5, 7), slots_420)):
        euler_fac = 1.0
        for p in p_facs:
            euler_fac *= 1.0 - chi4_val(p) * (p ** (-s075.real))
        l_filtered_euler = l_chi4_075.real * euler_fac
        l_filtered_direct = eval_periodic_block_series([(u, chi4_val(u)) for u in slots], anc, s075).real
        assert abs(l_filtered_euler - l_filtered_direct) < 1e-13

        wave0 = sum(chi4_val(u) * (u ** (-s075.real)) for u in slots)
        spine_ge1 = sum(
            chi4_val(u) * ((j * anc + u) ** (-s075.real))
            for j in range(1, j_cut_p4 + 1)
            for u in slots
        )
        total_ge1 = l_filtered_direct - wave0
        err_gt_25 = total_ge1 - spine_ge1

        bilateral_spine = spine_ge1 * spine_ge1
        bilateral_err = total_ge1 * total_ge1 - bilateral_spine
        receipts.anchor60_pincer_150_checks += 1

        p4_rows[anc] = {
            "anchor_A": anc,
            "coprime_slots": len(slots),
            "L_filtered_chi4_075": l_filtered_direct,
            "wave0": wave0,
            "spine_1_to_25": spine_ge1,
            "total_ge1": total_ge1,
            "abs_err_gt_25": abs(err_gt_25),
            "abs_bilateral_spine": abs(bilateral_spine),
            "abs_bilateral_err": abs(bilateral_err),
        }

    # Verify exact #150 FractionPair / RationalPincer inequalities from Lean
    a12_err_lo = Fraction(134, 10000)
    a60_err_lo = Fraction(130, 1000000000)
    a60_err_hi = Fraction(131, 1000000000)
    a420_err_hi = Fraction(31, 1000000000)
    a60_bilat_err_hi = Fraction(3, 10000000000)
    a60_bilat_spine_lo = Fraction(7, 10000000)

    assert p4_rows[12]["abs_err_gt_25"] >= float(a12_err_lo)
    assert float(a60_err_lo) <= p4_rows[60]["abs_err_gt_25"] <= float(a60_err_hi)
    assert p4_rows[420]["abs_err_gt_25"] <= float(a420_err_hi)
    assert p4_rows[60]["abs_bilateral_err"] <= float(a60_bilat_err_hi)
    assert float(a60_bilat_spine_lo) <= p4_rows[60]["abs_bilateral_spine"]
    # Exact cross-multiplication checks (zero float)
    assert a60_bilat_err_hi.numerator * a60_bilat_spine_lo.denominator < a60_bilat_spine_lo.numerator * a60_bilat_err_hi.denominator
    assert 100000 * (a60_err_hi.numerator * a12_err_lo.denominator) < a12_err_lo.numerator * a60_err_hi.denominator
    ratio_12_over_60 = p4_rows[12]["abs_err_gt_25"] / p4_rows[60]["abs_err_gt_25"]
    assert ratio_12_over_60 > 100000.0
    receipts.anchor60_pincer_150_checks += 7

    # Also verify Euler transfer for L_60(s, chi4) across critical-strip points
    anchor60_strip_checks: List[Dict[str, Any]] = []
    for s_lbl, s_val in s_strip_points + [("0.75+2i", complex(0.75, 2.0))]:
        l_chi4_s = eval_original_l_chi(chi4_val, 60, (2, 3, 5), s_val, receipts)
        l60_direct = eval_periodic_block_series([(u, chi4_val(u)) for u in slots_60], 60, s_val)
        l60_from_euler = (1.0 + 3.0 ** (-s_val)) * (1.0 - 5.0 ** (-s_val)) * l_chi4_s
        diff = abs(l60_direct - l60_from_euler)
        assert diff < 1e-12
        receipts.anchor60_pincer_150_checks += 1
        anchor60_strip_checks.append(
            {
                "s": s_lbl,
                "L60_chi4": complex_pair(l60_direct),
                "euler_transfer_abs_err": diff,
            }
        )

    guardrail_r10_12psk1 = {
        "id": "R10-GUARD-12PSK1",
        "status": "ACTIVE",
        "summary": (
            "12-PSK Thue-Morse block-sign modulation h_j = (-1)^{s_2(j)} raises vanishing moment order "
            "d = d_0 + K -> inf (entire continuation Re(s) > 1 - d -> -inf), but breaks multiplicativity "
            "(a(5)^2 = +1 != -1 = a(25), a(13)^2 != a(169), a(35) != a(5)*a(7)) and destroys any clean "
            "(1 - 2^{1-s}) or finite Euler-factor transfer back to L(s, chi_12), L(s, chi_4), L(s, chi_3). "
            "Post-sign multiplication of real/imag channels introduces h_j^2 = 1, locking chi_3 at d=1 "
            "(M_1 = -16 at 24 slots, -32 at 48 slots, -64 at 96 slots); decode-first-then-sign restores d=1->2->3->4. "
            "By contrast, #151 anchor60 (d=3, Re(s) > -2) achieves octupole continuation purely via the "
            "multiplicative Euler factor (1 + 3^{-s})(1 - 5^{-s}) L(s, chi_4), preserving critical-strip zeros."
        ),
    }

    return {
        "strip_transfer_comparison": transfer_rows,
        "infinite_tm_left_half_plane": tm_left_rows,
        "non_multiplicativity_counterexamples": non_mult_witnesses,
        "dyadic_anchor_alternation": dyadic_anchor_tests,
        "anchor60_pincer_150": {
            "c5P4_anchors_s075_J25": {str(k): v for k, v in p4_rows.items()},
            "A12_over_A60_error_ratio": ratio_12_over_60,
            "A60_err_pincer_fraction": [str(a60_err_lo), str(a60_err_hi)],
            "A60_bilateral_err_hi": str(a60_bilat_err_hi),
            "A60_bilateral_spine_lo": str(a60_bilat_spine_lo),
            "A60_strip_euler_transfer": anchor60_strip_checks,
        },
        "guardrail": guardrail_r10_12psk1,
    }


# ---------------------------------------------------------------------------
# Built-in NFF-LAW-2c Self-Audit (mirrors Tracking/Build_Audits/audit_nff_research_lab.py)
# ---------------------------------------------------------------------------


def self_audit_nff_law_2c(lab_dir: Path, own_script: Path) -> Dict[str, Any]:
    """Run AST + regex checks on own script and check zero CSVs in lab directory."""
    banned_exact = {
        "build_" + "spf",
        "pure_" + "gcd",
        "my_" + "gcd",
        "gcd_" + "exec",
        "lpf_" + "arr",
        "spf_" + "arr",
        "spf_" + "table",
        "mobius_" + "table_1d",
        "Akat" + "suka",
        "rosser_" + "iwaniec",
        "selberg_" + "F",
        "buchstab_" + "f",
        "F_" + "upper",
        "f_" + "lower",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "y_damp_" + "42",
        "ES_" + "Zeros",
        "ES" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
        "sym" + "py",
    }
    banned_roots = {"sym" + "py", "c" + "sv", "ES_" + "Zeros", "ES" + "Zeros", "Fiber" + "Space", "Five" + "UP"}
    banned_flat = {"lpf", "spf", "lpf_" + "arr", "spf_" + "arr", "spf_" + "table"}

    src = own_script.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(own_script))
    hits: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for al in node.names:
                rt = al.name.split(".")[0]
                if rt in banned_roots:
                    hits.append(f"BANNED_IMPORT:{al.name}:{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            rt = (node.module or "").split(".")[0]
            if rt in banned_roots:
                hits.append(f"BANNED_IMPORT_FROM:{node.module}:{node.lineno}")
            for al in node.names:
                if al.name in banned_exact or (rt == "math" and al.name == "g" + "cd"):
                    hits.append(f"BANNED_IMPORT_SYMBOL:{al.name}:{node.lineno}")
        elif isinstance(node, ast.Name) and node.id in banned_exact:
            hits.append(f"BANNED_NAME:{node.id}:{node.lineno}")
        elif isinstance(node, ast.Attribute):
            if node.attr in banned_exact or node.attr == "to_" + "csv":
                hits.append(f"BANNED_ATTR:{node.attr}:{node.lineno}")
            if isinstance(node.value, ast.Name) and node.value.id in ("math", "numpy", "np") and node.attr == "g" + "cd":
                hits.append(f"BANNED_GCD:{node.value.id}.{node.attr}:{node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow":
                if len(node.args) >= 3 or any(kw.arg == "mod" for kw in node.keywords):
                    hits.append(f"BANNED_POW_3ARG:{node.lineno}")
        elif isinstance(node, ast.Subscript):
            if isinstance(node.value, ast.Name) and node.value.id in banned_flat:
                hits.append(f"BANNED_FLAT_TABLE:{node.value.id}:{node.lineno}")
        elif isinstance(node, ast.Slice):
            if node.step is not None:
                ok_const = isinstance(node.step, ast.Constant) and isinstance(node.step.value, int)
                ok_neg1 = (
                    isinstance(node.step, ast.UnaryOp)
                    and isinstance(node.step.op, ast.USub)
                    and isinstance(node.step.operand, ast.Constant)
                    and node.step.operand.value == 1
                )
                if not (ok_const or ok_neg1):
                    hits.append(f"BANNED_VAR_STEP_SLICE:{getattr(node, 'lineno', 1)}")

    csv_files = [str(p.relative_to(lab_dir)) for p in lab_dir.rglob("*.csv")] if lab_dir.exists() else []
    for c in csv_files:
        hits.append(f"BANNED_CSV_FILE:{c}")

    return {
        "script_audited": own_script.name,
        "csv_files_count": len(csv_files),
        "hits": hits,
        "total_forbidden_hits": len(hits),
        "audit_passed": len(hits) == 0,
    }


def main() -> None:
    t0 = time.perf_counter()
    script_path = Path(__file__).resolve()
    lab_dir = script_path.parent
    receipt_path = lab_dir / "receipt_r10_w3.json"

    receipts = NativeOperatorReceipts()

    t_tr0 = time.perf_counter()
    transport_res = transport_wave_carrier_checks(receipts)
    t_tr = time.perf_counter() - t_tr0

    t_poly0 = time.perf_counter()
    poly_res = verify_12psk_polynomial_moment_law(receipts)
    t_poly = time.perf_counter() - t_poly0

    t_tail0 = time.perf_counter()
    tail_res = verify_whole_tail_bounds(receipts)
    t_tail = time.perf_counter() - t_tail0

    t_xfer0 = time.perf_counter()
    xfer_res = verify_dirichlet_transfer_and_anchor60(receipts)
    t_xfer = time.perf_counter() - t_xfer0

    results_payload: Dict[str, Any] = {
        "wave_shear_013_transport": transport_res,
        "polynomial_moment_law_12psk": poly_res,
        "whole_remaining_tail_bounds": tail_res,
        "dirichlet_transfer_and_anchor60": xfer_res,
    }
    results_sha256 = hashlib.sha256(
        json.dumps(results_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    elapsed_total = time.perf_counter() - t0
    timings = {
        "wave_shear_013_transport": round(t_tr, 6),
        "polynomial_moment_law": round(t_poly, 6),
        "whole_remaining_tail_bounds": round(t_tail, 6),
        "dirichlet_transfer_and_anchor60": round(t_xfer, 6),
    }

    nor = receipts.to_dict()
    assert len(nor) > 0 and all(isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in nor.values())

    audit_res = self_audit_nff_law_2c(lab_dir, script_path)
    assert audit_res["audit_passed"], f"Self-audit failed: {audit_res}"

    payload: Dict[str, Any] = {
        "run_id": "Run10-FPSK-12PSK-Goldbach-Band2-Lab-W3",
        "worker": "W3 (R3)",
        "elapsed_seconds": round(elapsed_total, 6),
        "timings_seconds": timings,
        "native_operator_receipts": nor,
        "results_sha256": results_sha256,
        "results": results_payload,
        "self_audit_nff_law_2c": audit_res,
        "audit_passed": bool(audit_res["audit_passed"]),
        "total_forbidden_hits": int(audit_res["total_forbidden_hits"]),
        "all_checks_ok": bool(audit_res["audit_passed"] and all(v > 0 for v in nor.values())),
    }

    receipt_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    print(
        json.dumps(
            {
                "run_id": payload["run_id"],
                "elapsed_seconds": payload["elapsed_seconds"],
                "results_sha256": payload["results_sha256"],
                "native_operator_receipts": payload["native_operator_receipts"],
                "convergent_tail_bounds_count": tail_res["convergent_tail_bounds_count"],
                "divergent_boundary_checks_count": tail_res["divergent_boundary_checks_count"],
                "A12_over_A60_error_ratio": xfer_res["anchor60_pincer_150"]["A12_over_A60_error_ratio"],
                "audit_passed": payload["audit_passed"],
                "all_checks_ok": payload["all_checks_ok"],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
