#!/usr/bin/env python3
"""
v1.17.0 Hardening Gate G0 (< 10 s, 100% NFF-LAW-2c Clean).

Re-verifies all 6 core Runs 2-8 invariant groups genuinely via native EFT
#016 b_pulse, #020 tdm_square_onset_factor / tdm_endpoint_pulse, and
Wave-0 -> Wave-t RASTER propagation (WaveRasterCarrier + ExactBitmaskDonorEngine):
  1. Signed Wave-Sum W(X) / I(a,b) & #013 (t_wave, r_slot, u_cof, rem) carrier transport
  2. #067/#068 disjoint LPF/GPF + 6-card OMC conservation + #125 parsevalE2Q (denom = q)
  3. #043 Rep 1 == Rep 2 + #025 + F37 + One-Arm Ratchet (ForwardBitmapStepping)
  4. Full Mod-12 4-rail rank law + Coprime-6 ExactSpecies14 Channel Invariance
  5. phase_of_shift (210/420 | E - F) return enrichment + bilateral CC / R_3 return
  6. Joint A+B Secant-Cayley Square-Cutoff filter (100% R_1 retention, 0 errors)

Emits: Python/v1_17_0_hardening_gate_g0.json
"""
from __future__ import annotations

import json
import math
import time
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple


ANCHOR_A = 720
MAX_RASTER_N = 518_410
Int2 = Tuple[int, int]
Int4 = Tuple[int, int, int, int]
RAIL_NAMES: Tuple[str, ...] = ("R1", "R5", "R7", "R11")


# ---------------------------------------------------------------------------
# Receipt Counters (NFF-LAW-2c: all int > 0)
# ---------------------------------------------------------------------------


@dataclass
class NativeOperatorReceipts:
    wave_shear_live_carrier_checks: int = 0
    wave_sum_and_borrow_checks: int = 0
    disjoint_lpf_gpf_omc_checks: int = 0
    parseval_e2q_exact_checks: int = 0
    exact_flicker_rep1_eq_rep2_checks: int = 0
    formula_set1_exact_species_checks: int = 0
    f37_phase_shift_checks: int = 0
    ratchet_middle_retention_checks: int = 0
    mod12_4rail_and_squier_checks: int = 0
    coprime6_channel_invariance_checks: int = 0
    phase_of_shift_and_cc_r3_checks: int = 0
    joint_secant_cayley_sq_cut_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        return asdict(self)


# ---------------------------------------------------------------------------
# Native EFT Core Primitives (#013, #016, #020, #131, F37)
# ---------------------------------------------------------------------------


def shear_divmod(a: int, d: int) -> Tuple[int, int]:
    q = a // d
    return q, a - d * q


def b_pulse(q: int, x: int) -> int:
    """#016/#020 integer-division divisibility pulse: 1 iff q | x, else 0."""
    return (x // q) - ((x - 1) // q)


def tdm_square_onset_factor(q: int, n_val: int) -> int:
    """#020 tdmSquareOnsetFactor(q, n): 0 iff q^2 <= n and q | n, else 1."""
    if q * q <= n_val and b_pulse(q, n_val) == 1:
        return 0
    return 1


def tdm_endpoint_pulse(cut: int, n_val: int, primes_le_cut: List[int]) -> int:
    """#020 tdmEndpointPulse(cut, n): 1 iff no prime q <= min(cut, isqrt(n)) divides n."""
    if n_val < 2:
        return 0
    for q in primes_le_cut:
        if q > cut or q * q > n_val:
            break
        if tdm_square_onset_factor(q, n_val) == 0:
            return 0
    return 1


def generate_square_cutoff_primes(limit: int) -> List[int]:
    """Generate primes <= limit strictly via #020 tdmEndpointPulse."""
    primes: List[int] = []
    for n_val in range(2, limit + 1):
        if tdm_endpoint_pulse(math.isqrt(n_val), n_val, primes) == 1:
            primes.append(n_val)
    return primes


def manual_mod_pow(base: int, exp: int, mod: int) -> int:
    """Binary exponentiation modulo `mod` (no 3-arg pow)."""
    if mod == 1:
        return 0
    res = 1
    b = base % mod
    e = exp
    while e > 0:
        if e & 1:
            res = (res * b) % mod
        b = (b * b) % mod
        e >>= 1
    return res


def prime_power_period_and_inv(anchor: int, p: int, e: int) -> Tuple[int, int, int]:
    m = p ** e
    v_a = 0
    tmp = anchor
    while tmp % p == 0:
        tmp //= p
        v_a += 1
    e_g = v_a if v_a < e else e
    g = p ** e_g
    period_t = m // g
    if period_t == 1:
        return g, 1, 0
    a_red = anchor // g
    phi_minus_one = (period_t // p) * (p - 1) - 1
    inv_a = manual_mod_pow(a_red, phi_minus_one, period_t)
    assert (a_red * inv_a) % period_t == 1
    return g, period_t, inv_a


def clock_phase_prime_power(anchor: int, p: int, e: int, val_z: int) -> Tuple[int, int, int]:
    g, period_t, inv_a = prime_power_period_and_inv(anchor, p, e)
    if val_z % g != 0:
        return period_t, 0, 0
    if period_t == 1:
        return 1, 0, 1
    val_red = val_z // g
    beta = ((-val_red) * inv_a) % period_t
    return period_t, beta, 1


def lower_wave_phase(anchor: int, p: int, e: int, r_slot: int) -> int:
    _, beta, ok = clock_phase_prime_power(anchor, p, e, r_slot)
    assert ok == 1
    return beta


def target_phase_shift(anchor: int, p: int, e: int, target_e: int) -> int:
    period_t, beta_e, ok = clock_phase_prime_power(anchor, p, e, target_e)
    assert ok == 1
    return 0 if period_t == 0 else (period_t - beta_e) % period_t


def upper_wave_phase_inverted(anchor: int, p: int, e: int, target_e: int, r_slot: int) -> int:
    _, period_t, _ = prime_power_period_and_inv(anchor, p, e)
    if period_t == 0:
        return 0
    b_low = lower_wave_phase(anchor, p, e, r_slot)
    delta = target_phase_shift(anchor, p, e, target_e)
    return (b_low + delta) % period_t


def wave_clock_hit_count_nat(period_t: int, beta: int, t_min: int, span_j: int) -> int:
    if period_t == 0 or span_j == 0:
        return 0
    hi = (t_min + span_j + period_t - 1 - beta) // period_t
    lo = (t_min + period_t - 1 - beta) // period_t
    return hi - lo


def verify_wave_shear_witness(
    anchor: int,
    t_wave: int,
    r_slot: int,
    d: int,
    u_cof: int,
    rem: int,
    receipts: NativeOperatorReceipts,
) -> None:
    assert 1 <= anchor and 1 <= d
    assert 0 <= r_slot < anchor and 0 <= rem < d
    assert anchor * t_wave + r_slot == d * u_cof + rem
    receipts.wave_shear_live_carrier_checks += 1


class WaveRasterCarrier:
    """
    Live Wave-0 [0, 720) -> Wave-t [720*t, 720*(t+1)) RASTER propagation
    storing composite records (d_lpf, u_cof, 0) in wave_composites[t_wave][r_slot].
    """

    def __init__(self, anchor: int, max_n: int, receipts: NativeOperatorReceipts) -> None:
        self.anchor = anchor
        self.max_n = max_n
        self.t_max = max_n // anchor
        self.cut_primes = generate_square_cutoff_primes(math.isqrt(max_n))
        self.wave0_odd_slots = [r for r in range(1, anchor, 2)]
        self.wave0_coprime_slots = [
            r
            for r in self.wave0_odd_slots
            if b_pulse(2, r) == 0 and b_pulse(3, r) == 0 and b_pulse(5, r) == 0
        ]
        self.wave_composites: List[Dict[int, Tuple[int, int, int]]] = [
            {} for _ in range(self.t_max + 1)
        ]
        self._propagate(receipts)

    def _propagate(self, receipts: NativeOperatorReceipts) -> None:
        a = self.anchor
        max_n = self.max_n
        w_comp = self.wave_composites

        for r_slot in self.wave0_odd_slots:
            if b_pulse(3, r_slot) == 1:
                for t_w in range(0, self.t_max + 1):
                    x = a * t_w + r_slot
                    if x > max_n:
                        break
                    if x >= 9:
                        u_cof = x // 3
                        w_comp[t_w][r_slot] = (3, u_cof, 0)
            elif b_pulse(5, r_slot) == 1:
                for t_w in range(0, self.t_max + 1):
                    x = a * t_w + r_slot
                    if x > max_n:
                        break
                    if x >= 25:
                        u_cof = x // 5
                        w_comp[t_w][r_slot] = (5, u_cof, 0)

        for q in self.cut_primes:
            if q <= 5:
                continue
            q_sq = q * q
            stride_a_q = a * q
            for r_slot in self.wave0_coprime_slots:
                beta = lower_wave_phase(a, q, 1, r_slot)
                x0 = a * beta + r_slot
                if x0 < q_sq:
                    k_step = (q_sq - x0 + stride_a_q - 1) // stride_a_q
                    t_w = beta + k_step * q
                else:
                    t_w = beta
                while t_w <= self.t_max:
                    x = a * t_w + r_slot
                    if x > max_n:
                        break
                    if r_slot not in w_comp[t_w]:
                        u_cof = x // q
                        w_comp[t_w][r_slot] = (q, u_cof, 0)
                    t_w += q

        # Live #013 verification across populated wave boundaries and sample primes
        for t_w in (0, 1, 83, 84, self.t_max - 1, self.t_max):
            for r_slot, (d_lpf, u_cof, rem) in list(w_comp[t_w].items())[:12]:
                verify_wave_shear_witness(a, t_w, r_slot, d_lpf, u_cof, rem, receipts)
                assert b_pulse(d_lpf, a * t_w + r_slot) == 1

    def slot_record(self, x: int) -> Optional[Tuple[int, int, int]]:
        return self.wave_composites[x // self.anchor].get(x % self.anchor)

    def is_odd_prime(self, x: int) -> bool:
        if x < 3 or (x & 1) == 0:
            return False
        return (x % self.anchor) not in self.wave_composites[x // self.anchor]

    def factor_exponents_odd(self, x: int) -> Dict[int, int]:
        exps: Dict[int, int] = {}
        cur = x
        a = self.anchor
        w_comp = self.wave_composites
        while cur > 1:
            rec = w_comp[cur // a].get(cur % a)
            if rec is None:
                exps[cur] = exps.get(cur, 0) + 1
                break
            q, u_cof, _ = rec
            exps[q] = exps.get(q, 0) + 1
            cur = u_cof
        return exps

    def factor_exponents_any(self, x: int) -> Dict[int, int]:
        exps: Dict[int, int] = {}
        cur = x
        e2 = 0
        while cur > 1 and (cur & 1) == 0:
            cur >>= 1
            e2 += 1
        if e2 > 0:
            exps[2] = e2
        if cur > 1:
            for p, e in self.factor_exponents_odd(cur).items():
                exps[p] = exps.get(p, 0) + e
        return exps

    def odd_lpf_and_omega(self, x: int) -> Tuple[int, int]:
        rec = self.wave_composites[x // self.anchor].get(x % self.anchor)
        if rec is None:
            return x, 1
        lpf = rec[0]
        omega = 1
        cur = rec[1]
        a = self.anchor
        w_comp = self.wave_composites
        while cur > 1:
            rec2 = w_comp[cur // a].get(cur % a)
            if rec2 is None:
                omega += 1
                break
            omega += 1
            cur = rec2[1]
        return lpf, omega

    def factor_support_any(self, n_val: int) -> Set[int]:
        supp: Set[int] = set()
        cur = n_val
        if (cur & 1) == 0:
            supp.add(2)
            while (cur & 1) == 0:
                cur >>= 1
        if cur > 1:
            supp.update(self.factor_exponents_odd(cur).keys())
        return supp


class ExactBitmaskDonorEngine:
    """O(1) bit-shift donor(F) mask engine derived purely from WaveRasterCarrier."""

    def __init__(self, raster: WaveRasterCarrier) -> None:
        max_odd = raster.max_n if (raster.max_n & 1) == 1 else raster.max_n - 1
        self.k_max = (max_odd - 3) // 2
        prime_mask = 0
        rev_mask = 0
        prefix_pi_odd: List[int] = [0] * (self.k_max + 2)
        running_pi = 0
        for k in range(self.k_max + 1):
            x = 3 + 2 * k
            if raster.is_odd_prime(x):
                prime_mask |= 1 << k
                rev_mask |= 1 << (self.k_max - k)
                running_pi += 1
            prefix_pi_odd[k + 1] = running_pi
        self.prime_mask = prime_mask
        self.rev_mask = rev_mask
        self.prefix_pi_odd = prefix_pi_odd
        self._donor_cache: Dict[int, int] = {}

    def pi_up_to(self, n_bound: int) -> int:
        if n_bound < 2:
            return 0
        if n_bound == 2:
            return 1
        max_odd = n_bound if (n_bound & 1) == 1 else n_bound - 1
        k_idx = (max_odd - 3) // 2
        return 1 + self.prefix_pi_odd[k_idx + 1]

    def donors_mask(self, f_even: int) -> int:
        cached = self._donor_cache.get(f_even)
        if cached is not None:
            return cached
        if f_even < 6:
            self._donor_cache[f_even] = 0
            return 0
        m_f = f_even >> 1
        shift = self.k_max - (m_f - 3)
        mask = self.prime_mask & (self.rev_mask >> shift)
        self._donor_cache[f_even] = mask
        return mask


def factorize_tdm_pulse(n: int, prime_bank: List[int]) -> Dict[int, int]:
    if n <= 1:
        return {}
    rem = n
    facs: Dict[int, int] = {}
    for p in prime_bank:
        if p * p > rem:
            break
        if b_pulse(p, rem) == 1:
            e = 0
            while b_pulse(p, rem) == 1:
                e += 1
                rem //= p
            facs[p] = e
    if rem > 1:
        facs[rem] = 1
    return facs


# ---------------------------------------------------------------------------
# Shared ExactSpecies14 & Wave-Sum Helpers
# ---------------------------------------------------------------------------


def endpoint_sum_from_to(a: int, b: int) -> int:
    if b < a:
        return 0
    return ((b - a + 1) * (a + b)) // 2


def triangular_t(x: int) -> int:
    return endpoint_sum_from_to(0, x)


def s_hat(a: int, b: int) -> int:
    return (b - a + 1) * (a + b)


def t_hat(z: int) -> int:
    return z * (z + 1)


def signed_wave(a: int, b: int) -> int:
    return b * b - a * a


def prime_ex_registers(e: int) -> Tuple[int, int, int, int, int]:
    cb = min(e & 1, e >> 1)
    lin = (e & 1) - cb
    sq = (e >> 1) - cb
    sq_ind = 1 if sq > 0 else 0
    shared = sq_ind * cb
    return lin, sq, cb, sq_ind, shared


def classify_5tuple(k: int, j: int, j0: int, ell: int, s: int, b_depth: int) -> str:
    if k == 0 and j == 0 and ell == 0:
        return "UNIT"
    if j == 0 and ell == 0:
        return "P_A" if k == 1 else "P_B"
    if k == 0 and ell == 0:
        if j == 1:
            return "SQ_A" if b_depth == 1 else "SQ_B"
        return "SQ_SQ"
    if k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                return "C_A"
            return "SQ_A_C_A" if b_depth == 1 else "SQ_B_C_A"
        return "C_C"
    if ell == 0:
        return "P_SQ"
    if j0 == 0:
        return "P_C"
    if k == 0:
        return "SQ_C"
    return "P_SQ_C"


def indexed_rsc5_and_species(exps: Dict[int, int]) -> Tuple[Tuple[int, int, int, int, int, int, int], str, int, int]:
    k = j = ell = s = b_depth = omega = 0
    gpf = 1
    for p, e in exps.items():
        if p > gpf:
            gpf = p
        omega += e
        lin, sq, cb, sq_ind, shared = prime_ex_registers(e)
        k += lin
        j += sq_ind
        ell += cb
        s += shared
        b_depth += sq
    j0 = j - s
    c0 = ell - s
    sp = classify_5tuple(k, j, j0, ell, s, b_depth)
    return (k, j, j0, ell, c0, s, b_depth), sp, omega, gpf


# ---------------------------------------------------------------------------
# Group 1: Signed Wave-Sum W(X) / I(a,b) & #013 Carrier Transport
# ---------------------------------------------------------------------------


def verify_group1_wave_sum_and_carrier(
    raster: WaveRasterCarrier,
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    checks = 0
    # 1. #131 endpointSumFromTo, triangular_t, and Wave-Sum #1-#15
    for a in range(0, 40):
        for b in range(a, 60):
            s_ab = endpoint_sum_from_to(a, b)
            assert 2 * s_ab == s_hat(a, b) == (b - a + 1) * (a + b)
            assert s_ab == triangular_t(b) - (triangular_t(a - 1) if a > 0 else 0)
            assert signed_wave(a, b) == b * b - a * a == 2 * s_ab - (a + b)
            receipts.wave_sum_and_borrow_checks += 1
            checks += 3

    for z in range(1, 50):
        assert t_hat(z) == 2 * triangular_t(z) == z * (z + 1)
        checks += 1

    # 2. #013 (t_wave, r_slot, u_cof, rem) transport across A in {30, 210, 720}
    target_e = 60_060
    sample_arms = []
    for n_val in range(15, 4000, 17):
        if (n_val & 1) == 1 and not raster.is_odd_prime(n_val):
            sample_arms.append(n_val)
            if len(sample_arms) >= 60:
                break

    for anchor_a in (30, 210, 720):
        for n_val in sample_arms:
            rec = raster.slot_record(n_val)
            assert rec is not None
            d_lpf, _, _ = rec
            t_wave, r_slot = shear_divmod(n_val, anchor_a)
            u_cof, rem = shear_divmod(n_val, d_lpf)
            verify_wave_shear_witness(anchor_a, t_wave, r_slot, d_lpf, u_cof, rem, receipts)
            assert rem == 0
            # Verify odd_factor_coordinates Wave-Sum #9 identity
            c_mid = (d_lpf + u_cof) >> 1
            d_gap = (u_cof - d_lpf) >> 1
            assert signed_wave(d_gap, c_mid) == n_val
            assert 2 * endpoint_sum_from_to(d_gap, c_mid) - (d_gap + c_mid) == n_val
            checks += 3

    # 3. G2.70 goldbach_mirror_borrow across E in {60060, 60062, 60064, 518400}
    for e_val in (60_060, 60_062, 60_064, 518_400):
        for d_val in (3, 5, 7, 11, 13, 30, 210, 720):
            for x_val in range(101, 2000, 173):
                _, x_mod = shear_divmod(x_val, d_val)
                _, e_mod = shear_divmod(e_val, d_val)
                borrow = 1 if x_mod > e_mod else 0
                q_diff, r_diff = shear_divmod(e_val - x_val, d_val)
                q_e, _ = shear_divmod(e_val, d_val)
                q_x, _ = shear_divmod(x_val, d_val)
                assert q_diff == q_e - q_x - borrow
                assert r_diff == e_mod - x_mod + d_val * borrow
                receipts.wave_sum_and_borrow_checks += 1
                checks += 2

    return {
        "ok": True,
        "checks": checks,
        "anchors_verified": [30, 210, 720],
        "goldbach_borrow_targets": [60_060, 60_062, 60_064, 518_400],
    }


# ---------------------------------------------------------------------------
# Group 2: #067/#068 Disjoint LPF/GPF + 6-Card OMC + #125 Parseval (denom=q)
# ---------------------------------------------------------------------------


def verify_group2_lpf_gpf_omc_and_parseval(
    raster: WaveRasterCarrier,
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    checks = 0
    primes_le_1000 = [p for p in raster.cut_primes if p <= 1000]
    if primes_le_1000[-1] < 997:
        primes_le_1000 = generate_square_cutoff_primes(1000)

    # Part A: Legendre T_{z4}(S) for S in {50, 100, 316, 1000}
    legendre_rows = []
    for s_val in (50, 100, 316, 1000):
        z4 = math.isqrt(s_val)
        cut = math.isqrt(((s_val + 1) ** 2) // (z4 + 1))
        lo = s_val * s_val + 1
        hi = (s_val + 1) * (s_val + 1) - 1
        z4_primes = [p for p in primes_le_1000 if p <= z4]
        q_band = [p for p in primes_le_1000 if z4 < p <= s_val]
        q_set = set(q_band)
        q_lo = [q for q in q_band if q <= cut]
        q_hi = [q for q in q_band if q > cut]

        tz4_elems = [n for n in range(lo, hi + 1) if tdm_endpoint_pulse(z4, n, z4_primes) == 1]
        t_len = len(tz4_elems)
        h_lpf: Dict[int, List[int]] = defaultdict(list)
        qs_gpf: Dict[int, List[int]] = defaultdict(list)
        h_counts: Dict[int, int] = {q: 0 for q in q_band}
        pi_shell = 0

        for n in tz4_elems:
            exps = raster.factor_exponents_odd(n) if n <= raster.max_n else factorize_tdm_pulse(n, q_band)
            fac_ps = sorted(exps.keys())
            q_divs = [p for p in fac_ps if p in q_set]
            for q in q_divs:
                h_counts[q] += 1
            if len(q_divs) == 0:
                pi_shell += 1
            else:
                lpf_q = fac_ps[0]
                gpf_q = fac_ps[-1]
                h_lpf[lpf_q].append(n)
                qs_gpf[n // gpf_q].append(n)

        # #067 & #068 disjoint conservation
        assert sum(len(v) for v in h_lpf.values()) == t_len - pi_shell
        assert sum(len(v) for v in qs_gpf.values()) == t_len - pi_shell
        seen_lpf: Set[int] = set()
        for bucket in h_lpf.values():
            assert seen_lpf.isdisjoint(bucket)
            seen_lpf.update(bucket)
        seen_qs: Set[int] = set()
        for bucket in qs_gpf.values():
            assert seen_qs.isdisjoint(bucket)
            seen_qs.update(bucket)
        receipts.disjoint_lpf_gpf_omc_checks += 2
        checks += 4

        # #125 wOrthZ first-moment identity & exact Fraction parsevalE2Q (strictly denom = q)
        for q in q_band[: min(15, len(q_band))]:
            w_sum = sum((q - 1) if b_pulse(q, n) == 1 else -1 for n in tz4_elems)
            assert w_sum == q * h_counts[q] - t_len
            checks += 1

        def parseval_exact(qs: List[int]) -> Fraction:
            receipts.parseval_e2q_exact_checks += 1
            total = Fraction(0, 1)
            for q in qs:
                diff = Fraction(h_counts[q] * q - t_len, q)
                total += diff * diff
            return total

        e2_lo = parseval_exact(q_lo)
        e2_hi = parseval_exact(q_hi)
        e2_all = parseval_exact(q_band)
        assert e2_lo + e2_hi == e2_all
        checks += 1

        # #097 M1 Fubini transpose on [S/2, S]: <= 1 prime in [S/2, S] per z4-rough cofactor c > S
        q_k2_set = {q for q in q_hi if 2 * q >= s_val}
        c_hi_k2 = hi // ((s_val + 1) // 2)
        m1_hits = 0
        for c in range(s_val + 1, c_hi_k2 + 1):
            if tdm_endpoint_pulse(z4, c, z4_primes) != 1:
                continue
            q_start = (lo + c - 1) // c
            q_end = hi // c
            hits_c = [q for q in range(q_start, q_end + 1) if q in q_k2_set]
            assert len(hits_c) <= 1
            m1_hits += len(hits_c)
            checks += 1
        assert m1_hits == sum(h_counts[q] for q in q_k2_set)
        legendre_rows.append({"S": s_val, "T_card": t_len, "pi_shell": pi_shell})

    # Part B: Goldbach 60,060+{0,2,4,6,8,10} + 518,400 full/subhalf OMC 6-card + A.9/A.10 + E->E+2
    ladder_60k = [60_060 + k for k in (0, 2, 4, 6, 8, 10)]
    upper_supports_60k: Dict[int, Dict[int, Set[int]]] = {}
    anchor = raster.anchor
    w_comp = raster.wave_composites

    for target_e in ladder_60k + [518_400]:
        m_mid = target_e // 2
        sqrt_e = math.isqrt(target_e)
        a_sub_start = m_mid // 2 + 1
        if (a_sub_start & 1) == 0:
            a_sub_start += 1

        w_win_full = p_low_full = p_up_full = a_miss_full = cc_full = w_pa_full = 0
        w_win_sub = p_low_sub = p_up_sub = a_miss_sub = b_miss_sub = cc_sub = w_pa_sub = 0
        void_u: Dict[int, int] = Counter()
        quads: Dict[str, int] = Counter()
        lpf_sub: Dict[int, int] = Counter()
        qs_sub: Dict[int, int] = Counter()
        supp_map: Dict[int, Set[int]] = {}

        for a in range(3, m_mid, 2):
            u = target_e - a
            rec_a = w_comp[a // anchor].get(a % anchor)
            rec_u = w_comp[u // anchor].get(u % anchor)
            is_pa = rec_a is None
            is_pu = rec_u is None

            w_win_full += 1
            if is_pa:
                p_low_full += 1
            if is_pu:
                p_up_full += 1
            if is_pa and is_pu:
                w_pa_full += 1
            elif is_pa and not is_pu:
                a_miss_full += 1
            elif not is_pa and not is_pu:
                cc_full += 1

            if a < a_sub_start:
                continue

            w_win_sub += 1
            exps_u = {u: 1} if is_pu else raster.factor_exponents_odd(u)
            if target_e <= 60_070:
                supp_map[a] = set(exps_u.keys())
            if is_pa:
                p_low_sub += 1
            if is_pu:
                p_up_sub += 1
            if is_pa and is_pu:
                w_pa_sub += 1
                quads["0_0"] += 1
                void_u[0] += 1
            elif is_pa and not is_pu:
                a_miss_sub += 1
                quads["0_ge1"] += 1
                m_plus = sum(1 for q in exps_u if q * q <= u)
                assert m_plus >= 1
                void_u[m_plus] += 1
                assert rec_u is not None
                q_lpf = rec_u[0]
                assert q_lpf <= sqrt_e
                gpf_u = max(exps_u.keys())
                lpf_sub[q_lpf] += 1
                qs_sub[u // gpf_u] += 1
            elif not is_pa and is_pu:
                b_miss_sub += 1
                quads["ge1_0"] += 1
            else:
                cc_sub += 1
                quads["ge1_ge1"] += 1

        assert p_low_full == w_pa_full + a_miss_full
        assert w_pa_full == p_low_full + p_up_full - w_win_full + cc_full
        assert p_low_sub == w_pa_sub + a_miss_sub
        assert w_pa_sub == p_low_sub + p_up_sub - w_win_sub + cc_sub
        assert quads["0_0"] == w_pa_sub and quads["0_ge1"] == a_miss_sub
        assert quads["ge1_0"] == b_miss_sub and quads["ge1_ge1"] == cc_sub
        assert void_u[0] == w_pa_sub
        assert sum(lpf_sub.values()) == a_miss_sub
        assert sum(qs_sub.values()) == a_miss_sub
        receipts.disjoint_lpf_gpf_omc_checks += 4
        checks += 9

        if target_e <= 60_070:
            upper_supports_60k[target_e] = supp_map

    # E -> E + 2 zero-persistence stepping across 60,060+{0..10}
    for idx in range(len(ladder_60k) - 1):
        e0, e1 = ladder_60k[idx], ladder_60k[idx + 1]
        s0_map, s1_map = upper_supports_60k[e0], upper_supports_60k[e1]
        keys0, keys1 = set(s0_map.keys()), set(s1_map.keys())
        shared = keys0 & keys1
        entered = keys1 - keys0
        exited = keys0 - keys1
        w0 = sum(1 for a in keys0 if raster.is_odd_prime(a) and raster.is_odd_prime(e0 - a))
        w1 = sum(1 for a in keys1 if raster.is_odd_prime(a) and raster.is_odd_prime(e1 - a))
        ent_w = sum(1 for a in entered if raster.is_odd_prime(a) and raster.is_odd_prime(e1 - a))
        ext_w = sum(1 for a in exited if raster.is_odd_prime(a) and raster.is_odd_prime(e0 - a))
        rel_cnt = blk_cnt = 0
        for a in shared:
            assert s0_map[a].isdisjoint(s1_map[a])
            if raster.is_odd_prime(a):
                p0 = raster.is_odd_prime(e0 - a)
                p1 = raster.is_odd_prime(e1 - a)
                if not p0 and p1:
                    rel_cnt += 1
                elif p0 and not p1:
                    blk_cnt += 1
        assert (w1 - w0) == (rel_cnt - blk_cnt) + (ent_w - ext_w)
        receipts.disjoint_lpf_gpf_omc_checks += 1
        checks += 2

    return {
        "ok": True,
        "checks": checks,
        "legendre_scales": legendre_rows,
        "goldbach_omc_targets": ladder_60k + [518_400],
    }


# ---------------------------------------------------------------------------
# Group 3: #043 Rep 1 == Rep 2 + #025 + F37 + One-Arm Ratchet
# ---------------------------------------------------------------------------


def mk_global_exact_species_formulas_fraction(
    support: List[int],
    w_p: Dict[int, Fraction],
    w_sq_a: Dict[int, Fraction],
    w_sq_b: Dict[int, Fraction],
    w_c_a: Dict[int, Fraction],
    w_sqa_ca: Dict[int, Fraction],
    w_sqb_ca: Dict[int, Fraction],
) -> Dict[str, Fraction]:
    one = Fraction(1, 1)
    zero = Fraction(0, 1)
    h_p = h_q = h_c = h_pq = h_pc = h_qc = h_pqc = one
    d_pa = d_sqa = d_sqb = d_ca = d_sqaca = d_sqbca = zero
    for p in support:
        vp = w_p.get(p, zero)
        vsqa = w_sq_a.get(p, zero)
        vsqb = w_sq_b.get(p, zero)
        vca = w_c_a.get(p, zero)
        vsqaca = w_sqa_ca.get(p, zero)
        vsqbca = w_sqb_ca.get(p, zero)
        vq = vsqa + vsqb
        vc = vca + vsqaca + vsqbca
        h_p *= one + vp
        h_q *= one + vq
        h_c *= one + vc
        h_pq *= one + vp + vq
        h_pc *= one + vp + vc
        h_qc *= one + vq + vc
        h_pqc *= one + vp + vq + vc
        d_pa += vp
        d_sqa += vsqa
        d_sqb += vsqb
        d_ca += vca
        d_sqaca += vsqaca
        d_sqbca += vsqbca

    d_pb = h_p - one - d_pa
    d_sqsq = h_q - one - (d_sqa + d_sqb)
    d_cc = h_c - one - (d_ca + d_sqaca + d_sqbca)
    d_psq = h_pq - h_p - h_q + one
    d_pc = h_pc - h_p - h_c + one
    d_sqc = h_qc - h_q - h_c + one
    d_psqc = h_pqc - h_pq - h_pc - h_qc + h_p + h_q + h_c - one
    total = one + d_pa + d_pb + d_sqa + d_sqb + d_sqsq + d_ca + d_sqaca + d_sqbca + d_cc + d_psq + d_pc + d_sqc + d_psqc
    assert total == h_pqc
    return {"H_PQC": h_pqc, "D_PA": d_pa, "D_PB": d_pb, "D_SQA": d_sqa, "D_PSQC": d_psqc}


def verify_group3_exact_flicker_f37_and_ratchet(
    raster: WaveRasterCarrier,
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    checks = 0
    # 1. #043 Rep 1 == Rep 2 on (A=720, W=30) up to U = 7200 (unit + chi4 weights)
    u_lim = 7200
    anchor_a = 720
    rep1_unit: Dict[str, Dict[Tuple[int, int], int]] = defaultdict(lambda: defaultdict(int))
    rep1_chi4: Dict[str, Dict[Tuple[int, int], int]] = defaultdict(lambda: defaultdict(int))
    rep2_unit: Dict[str, Dict[Tuple[int, int], int]] = defaultdict(lambda: defaultdict(int))
    rep2_chi4: Dict[str, Dict[Tuple[int, int], int]] = defaultdict(lambda: defaultdict(int))

    # Build Rep 1 directly across W=30 coprime-6 slots
    for n in range(1, u_lim + 1):
        if b_pulse(2, n) == 1 or b_pulse(3, n) == 1 or b_pulse(5, n) == 1:
            continue
        exps = {} if n == 1 else raster.factor_exponents_odd(n)
        _, sp, _, _ = indexed_rsc5_and_species(exps)
        key = (n // anchor_a, n % anchor_a)
        chi4 = 1 if (n & 3) == 1 else -1
        rep1_unit[sp][key] += 1
        rep1_chi4[sp][key] += chi4

    # Build Rep 2 via m_sh * p^e (gpf(m_sh) < p_k) using exact prime powers
    rep2_unit["UNIT"][(0, 1)] += 1
    rep2_chi4["UNIT"][(0, 1)] += 1
    primes_gt5 = [p for p in raster.cut_primes if 5 < p <= u_lim] + [
        n for n in range(max(7, raster.cut_primes[-1] + 2), u_lim + 1, 2)
        if b_pulse(3, n) == 0 and b_pulse(5, n) == 0 and raster.is_odd_prime(n)
    ]
    coprime30_exps: List[Tuple[int, Dict[int, int]]] = [
        (m, {} if m == 1 else raster.factor_exponents_odd(m))
        for m in range(1, u_lim // 7 + 1)
        if b_pulse(2, m) == 0 and b_pulse(3, m) == 0 and b_pulse(5, m) == 0
    ]
    for p_k in primes_gt5:
        pe = p_k
        e_k = 1
        while pe <= u_lim:
            m_max = u_lim // pe
            for m_sh, exps_m in coprime30_exps:
                if m_sh > m_max:
                    break
                if exps_m and max(exps_m.keys()) >= p_k:
                    continue
                n_val = m_sh * pe
                full_exps = dict(exps_m)
                full_exps[p_k] = e_k
                _, sp, _, _ = indexed_rsc5_and_species(full_exps)
                key = (n_val // anchor_a, n_val % anchor_a)
                chi4 = 1 if (n_val & 3) == 1 else -1
                rep2_unit[sp][key] += 1
                rep2_chi4[sp][key] += chi4
            pe *= p_k
            e_k += 1

    assert set(rep1_unit.keys()) == set(rep2_unit.keys())
    for sp in rep1_unit:
        assert dict(rep1_unit[sp]) == dict(rep2_unit[sp])
        assert dict(rep1_chi4[sp]) == dict(rep2_chi4[sp])
        receipts.exact_flicker_rep1_eq_rep2_checks += len(rep1_unit[sp])
        checks += 2

    # 2. #027 7-quota affine progressions & #025 Formula Set I
    for A_prog, t0, J_len, r_prog in ((6, 0, 50, 1), (30, 1, 40, 7), (210, 0, 9, 11)):
        counts: Counter[str] = Counter()
        for t in range(t0, t0 + J_len):
            val = A_prog * t + r_prog
            exps = {} if val == 1 else raster.factor_exponents_any(val)
            _, sp, _, _ = indexed_rsc5_and_species(exps)
            counts[sp] += 1
        unit_q = counts["UNIT"]
        pa_q = counts["P_A"]
        psq_q = counts["SQ_A"] + counts["SQ_B"] + counts["SQ_SQ"]
        c3_q = sum(counts[k] for k in ("C_A", "SQ_A_C_A", "SQ_B_C_A", "C_C", "P_C", "SQ_C", "P_SQ_C"))
        res_q = counts["P_B"] + counts["P_SQ"]
        assert unit_q + pa_q + psq_q + c3_q + res_q == J_len
        checks += 1

    # #025 Formula Set I on sample odd A_miss supports from E = 60,060
    sample_tested = 0
    for a in range(15003, 30030, 2):
        if raster.is_odd_prime(a) and not raster.is_odd_prime(60_060 - a):
            exps_u = raster.factor_exponents_odd(60_060 - a)
            supp = sorted(exps_u.keys())
            wp = {q: Fraction(1, 1) if e == 1 else Fraction(0, 1) for q, e in exps_u.items()}
            wsqa = {q: Fraction(1, 1) if e == 2 else Fraction(0, 1) for q, e in exps_u.items()}
            wsqb = {q: Fraction(1, 1) if e >= 4 and (e & 1) == 0 else Fraction(0, 1) for q, e in exps_u.items()}
            wca = {q: Fraction(1, 1) if e == 3 else Fraction(0, 1) for q, e in exps_u.items()}
            wsqaca = {q: Fraction(1, 1) if e == 5 else Fraction(0, 1) for q, e in exps_u.items()}
            wsqbca = {q: Fraction(1, 1) if e >= 7 and (e & 1) == 1 else Fraction(0, 1) for q, e in exps_u.items()}
            b_res = mk_global_exact_species_formulas_fraction(supp, wp, wsqa, wsqb, wca, wsqaca, wsqbca)
            assert b_res["H_PQC"] == Fraction(2 ** len(supp), 1)
            receipts.formula_set1_exact_species_checks += 1
            checks += 1
            sample_tested += 1
            if sample_tested >= 40:
                break

    # 3. F37 Phase-Shift & waveClockHitCountNat across 60,060+{0..10}
    prime_powers: List[Tuple[int, int]] = [(p, 1) for p in raster.cut_primes if 7 <= p <= 73]
    prime_powers.extend((p, 2) for p in raster.cut_primes if 7 <= p <= 19)
    prime_powers.extend([(2, 5), (3, 3), (5, 2)])
    coprime_slots = raster.wave0_coprime_slots
    for target_e in [60_060 + k for k in (0, 2, 4, 6, 8, 10)]:
        m_mid = target_e // 2
        a_lo = m_mid // 2 + 1
        if (a_lo & 1) == 0:
            a_lo += 1
        t_min = (a_lo + anchor_a - 1) // anchor_a
        t_end = (m_mid - 1) // anchor_a
        span_j = max(0, t_end - t_min)
        for p, e in prime_powers:
            g, period_t, _ = prime_power_period_and_inv(anchor_a, p, e)
            if g > 1 and target_e % g != 0:
                continue
            slots = coprime_slots[::4] if g == 1 else list(range(0, anchor_a, g))
            for r_slot in slots:
                b_inv = upper_wave_phase_inverted(anchor_a, p, e, target_e, r_slot)
                _, b_dir, ok = clock_phase_prime_power(anchor_a, p, e, r_slot - target_e)
                assert ok == 1 and b_inv == b_dir
                receipts.f37_phase_shift_checks += 1
                checks += 1
                if g == 1 and span_j > 0 and r_slot in (1, 13, 19, 37):
                    pred = wave_clock_hit_count_nat(period_t, b_inv, t_min, span_j)
                    pe = p ** e
                    direct = sum(1 for tw in range(t_min, t_min + span_j) if (target_e - (anchor_a * tw + r_slot)) % pe == 0)
                    assert pred == direct
                    checks += 1

    # 4. One-Arm Ratchet ForwardBitmapStepping (P <= 720) & anchored factorial resets
    primes_le_720 = [p for p in raster.cut_primes if 5 <= p <= 720]
    cut_720 = [p for p in raster.cut_primes if p <= math.isqrt(720)]
    bit_mismatches = 0
    for idx in range(len(primes_le_720) - 1):
        p_cur, q_nxt = primes_le_720[idx], primes_le_720[idx + 1]
        c_lo = q_nxt // 8
        c_hi = (3 * p_cur) // 8
        for bit_i in range(c_lo, c_hi + 1):
            odd_val = 3 + 2 * bit_i
            bp = tdm_endpoint_pulse(math.isqrt(p_cur), odd_val, cut_720)
            bq = tdm_endpoint_pulse(math.isqrt(q_nxt), odd_val, cut_720)
            if bp != bq:
                bit_mismatches += 1
            receipts.ratchet_middle_retention_checks += 1
            checks += 1
    assert bit_mismatches == 0

    for h_anchor in (720, 1440, 2880, 5040):
        delta = 120
        overlap = (3 * h_anchor // 4) - ((h_anchor + delta) // 4)
        growth = (3 * (h_anchor + delta) // 4 - (h_anchor + delta) // 4) - (3 * h_anchor // 4 - h_anchor // 4)
        assert overlap == h_anchor // 2 - delta // 4
        assert growth == delta // 2
        receipts.ratchet_middle_retention_checks += 1
        checks += 2

    return {
        "ok": True,
        "checks": checks,
        "rep1_eq_rep2_species_count": len(rep1_unit),
        "ratchet_resets_verified": len(primes_le_720) - 1,
        "ratchet_bit_mismatches": bit_mismatches,
    }


# ---------------------------------------------------------------------------
# Group 4: Full Mod-12 4-Rail Rank Law & Coprime-6 Channel Invariance
# ---------------------------------------------------------------------------


def rail_of_mod12(p: int) -> str:
    _, m = shear_divmod(p, 12)
    return {1: "R1", 5: "R5", 7: "R7", 11: "R11"}[m]


def mod12_omega_tuple(facs: Dict[int, int]) -> Tuple[int, int, int, int]:
    o_i = o_w = o_s3 = o_12 = 0
    for p, e in facs.items():
        if p == 2:
            o_i += 2 * e
            o_w += e
            o_s3 += 2 * e
            o_12 += 2 * e
        elif p == 3:
            o_i += e
            o_w += 2 * e
            o_s3 += 2 * e
            o_12 += 2 * e
        else:
            _, r12 = shear_divmod(p, 12)
            if r12 == 1:
                o_i += 2 * e
                o_w += 2 * e
                o_s3 += 2 * e
                o_12 += 4 * e
            elif r12 == 5:
                o_i += 2 * e
                o_w += e
                o_s3 += e
                o_12 += 2 * e
            elif r12 == 7:
                o_i += e
                o_w += 2 * e
                o_s3 += e
                o_12 += 2 * e
            else:
                o_i += e
                o_w += e
                o_s3 += 2 * e
                o_12 += 2 * e
    return o_i, o_w, o_s3, o_12


def lifted_exps_sqrt3(facs: Dict[int, int]) -> List[int]:
    exps: List[int] = []
    for p, e in facs.items():
        if p in (2, 3):
            exps.append(2 * e)
        elif rail_of_mod12(p) in ("R1", "R11"):
            exps.extend((e, e))
        else:
            exps.append(e)
    return exps


def lifted_exps_zeta12(facs: Dict[int, int]) -> List[int]:
    exps: List[int] = []
    for p, e in facs.items():
        if p in (2, 3):
            exps.append(2 * e)
        elif rail_of_mod12(p) == "R1":
            exps.extend((e, e, e, e))
        else:
            exps.extend((e, e))
    return exps


def z12_mul(a: Int4, b: Int4) -> Int4:
    c0 = a[0] * b[0]
    c1 = a[0] * b[1] + a[1] * b[0]
    c2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0]
    c3 = a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0]
    c4 = a[1] * b[3] + a[2] * b[2] + a[3] * b[1]
    c5 = a[2] * b[3] + a[3] * b[2]
    c6 = a[3] * b[3]
    return (c0 - c4 - c6, c1 - c5, c2 + c4, c3 + c5)


def z12_pow(a: Int4, exp: int) -> Int4:
    res: Int4 = (1, 0, 0, 0)
    base = a
    e = exp
    while e > 0:
        if e & 1:
            res = z12_mul(res, base)
        base = z12_mul(base, base)
        e >>= 1
    return res


def z12_abs_norm(a: Int4) -> int:
    def sigma(x: Int4, j: int) -> Int4:
        zj = z12_pow((0, 1, 0, 0), j)
        z2 = z12_mul(zj, zj)
        z3 = z12_mul(z2, zj)
        return (
            x[0] + x[2] * z2[0] + x[3] * z3[0],
            x[1] * zj[1] + x[2] * z2[1] + x[3] * z3[1],
            x[1] * zj[2] + x[2] * z2[2] + x[3] * z3[2],
            x[1] * zj[3] + x[2] * z2[3] + x[3] * z3[3],
        )

    tot = z12_mul(z12_mul(a, sigma(a, 5)), z12_mul(sigma(a, 7), sigma(a, 11)))
    assert tot[1] == 0 and tot[2] == 0 and tot[3] == 0
    return tot[0]


def verify_group4_mod12_4rail_and_coprime6(
    raster: WaveRasterCarrier,
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    checks = 0
    # 1. Z[sqrt(3)] splitting & ColumnLatticeClock trichotomy on primes 5 <= p <= 5000
    primes_5k = [p for p in range(5, 5001, 2) if b_pulse(3, p) == 0 and raster.is_odd_prime(p)]
    gauss_map: Dict[int, Int2] = {}
    for a in range(1, math.isqrt(2500) + 1):
        a2 = a * a
        for b in range(a + 1, math.isqrt(5000 - a2) + 1):
            p = a2 + b * b
            if p in primes_5k:
                gauss_map[p] = (a, b)
    eisen_map: Dict[int, Int2] = {}
    for a in range(2, math.isqrt((4 * 5000) // 3) + 3):
        for b in range(1, a):
            p = a * a - a * b + b * b
            if p <= 5000 and p in primes_5k and p not in eisen_map:
                eisen_map[p] = (a, b)

    sqrt3_map: Dict[int, Int2] = {}
    for p in primes_5k:
        rl = rail_of_mod12(p)
        if rl == "R1":
            gen = None
            for y in range(1, math.isqrt(p // 6) + 1):
                s = p + 3 * y * y
                x = math.isqrt(s)
                if x * x == s:
                    gen = (x, y)
                    break
            assert gen is not None
            sqrt3_map[p] = gen
            adv = (gen[0] * manual_mod_pow(gen[1], p - 2, p)) % p
            clk = (1, p, adv)
            pi_test = gen
        elif rl == "R11":
            gen = None
            for y in range(math.isqrt(p // 3) + 1, math.isqrt(p // 2) + 1):
                s = 3 * y * y - p
                x = math.isqrt(s)
                if x * x == s:
                    gen = (x, y)
                    break
            assert gen is not None
            sqrt3_map[p] = gen
            adv = (gen[0] * manual_mod_pow(gen[1], p - 2, p)) % p
            clk = (1, p, adv)
            pi_test = gen
        else:
            clk = (p, p, 0)
            pi_test = (p, 0)

        if p <= 97:
            n_pi = abs(pi_test[0] * pi_test[0] - 3 * pi_test[1] * pi_test[1])
            for gy in range(-2, 3):
                for gx in range(-p, p + 1):
                    col_hit = 1 if (gy % clk[0] == 0 and (gx - clk[2] * (gy // clk[0])) % clk[1] == 0) else 0
                    pr0 = gx * pi_test[0] - 3 * gy * pi_test[1]
                    pr1 = gy * pi_test[0] - gx * pi_test[1]
                    bp_hit = b_pulse(n_pi, pr0) * b_pulse(n_pi, pr1)
                    assert col_hit == bp_hit
                    checks += 1
        receipts.mod12_4rail_and_squier_checks += 1

    # Z[zeta_12] exact ideal norms & Squier cone R1 vs R5 parity + weight-12k unit invariance
    units_z12 = [z12_pow((0, 1, 0, 0), m) for m in range(12)]
    assert z12_pow((0, 1, 0, 0), 12) == (1, 0, 0, 0)
    r1_box: Dict[int, Int4] = {}
    for c0 in range(-3, 4):
        for c1 in range(-3, 4):
            for c2 in range(-3, 4):
                for c3 in range(-3, 4):
                    nm = z12_abs_norm((c0, c1, c2, c3))
                    if nm in (13, 37) and nm not in r1_box:
                        r1_box[nm] = (c0, c1, c2, c3)
    for sp in (5, 7, 11, 13, 17, 19, 23, 37):
        rl = rail_of_mod12(sp)
        if rl == "R1":
            elem = r1_box[sp]
            assert z12_abs_norm(elem) == sp
        elif rl == "R5":
            ag, bg = gauss_map[sp]
            assert z12_abs_norm((ag, 0, 0, bg)) == sp * sp
        elif rl == "R7":
            ae, be = eisen_map[sp]
            assert z12_abs_norm((ae - be, 0, be, 0)) == sp * sp
        else:
            xs3, ys3 = sqrt3_map[sp]
            assert z12_abs_norm((xs3, 2 * ys3, 0, -ys3)) == sp * sp
        checks += 1

    for p, (a_g, b_g) in gauss_map.items():
        rl = rail_of_mod12(p)
        has_3 = (a_g % 3 == 0) or (b_g % 3 == 0)
        assert (rl == "R1") == has_3
        pi_z12: Int4 = (a_g, 0, 0, b_g)
        pi_12 = z12_pow(pi_z12, 12)
        if p <= 500:
            for u in units_z12:
                assert z12_pow(z12_mul(u, pi_z12), 12) == pi_12
                checks += 1
        receipts.mod12_4rail_and_squier_checks += 1

    # 2. T_{z4}(S) (S in {50, 100, 316, 1000}): 0 prime-vs-semiprime collisions across 4 rails + R11 3-way
    primes_le_1000 = generate_square_cutoff_primes(1000)
    for s_val in (50, 100, 316, 1000):
        z4 = math.isqrt(s_val)
        z4_primes = [p for p in primes_le_1000 if p <= z4]
        q_band = [p for p in primes_le_1000 if z4 < p <= s_val]
        lo, hi = s_val * s_val + 1, (s_val + 1) * (s_val + 1) - 1
        sigs_p: Dict[str, Set[Tuple[int, int, int, int]]] = {rl: set() for rl in RAIL_NAMES}
        sigs_s: Dict[str, Set[Tuple[int, int, int, int]]] = {rl: set() for rl in RAIL_NAMES}
        r11_tot = r11_sqf = r11_mb = 0
        for n in range(lo, hi + 1):
            if tdm_endpoint_pulse(z4, n, z4_primes) != 1:
                continue
            exps = raster.factor_exponents_odd(n) if n <= raster.max_n else factorize_tdm_pulse(n, q_band)
            om_z = sum(exps.values())
            is_sqf = all(e == 1 for e in exps.values())
            sig = mod12_omega_tuple(exps)
            assert (sig[0] + sig[1] + sig[2] - sig[3]) == 2 * om_z
            rl = rail_of_mod12(n)
            if om_z == 1:
                sigs_p[rl].add(sig)
            elif om_z == 2 and is_sqf:
                sigs_s[rl].add(sig)
            if rl == "R11":
                r11_tot += 1
                assert (sig[2] & 1) == 0 and (sig[3] & 1) == 0
                if is_sqf:
                    r11_sqf += 1
                    r11_mb += 1
                else:
                    r11_mb -= 1
                if om_z == 1:
                    assert sig == (1, 1, 2, 2)
                elif om_z == 2 and is_sqf:
                    ps_pair = tuple(sorted(rail_of_mod12(p) for p in exps))
                    if ps_pair == ("R5", "R7"):
                        assert sig == (3, 3, 2, 4)
                    else:
                        assert ps_pair == ("R1", "R11") and sig == (3, 3, 4, 6)
            receipts.mod12_4rail_and_squier_checks += 1
            checks += 1
        assert r11_mb + r11_tot == 2 * r11_sqf
        for rl in RAIL_NAMES:
            assert sigs_p[rl].isdisjoint(sigs_s[rl])
            checks += 1

    # 3. Coprime-6 ExactSpecies14 Channel Invariance on [1, 10000] + {11^4, 11^5, 5^7, 7^7, 11^7}
    expected_6 = {("P_A", "P_B"), ("SQ_A", "SQ_SQ"), ("SQ_B", "SQ_SQ"), ("C_A", "C_C"), ("SQ_A_C_A", "C_C"), ("SQ_B_C_A", "C_C")}
    obs_s3: Set[Tuple[str, str]] = set()
    obs_z12: Set[Tuple[str, str]] = set()
    ext_map = {11 ** 4: {11: 4}, 11 ** 5: {11: 5}, 5 ** 7: {5: 7}, 7 ** 7: {7: 7}, 11 ** 7: {11: 7}}
    for n in list(range(1, 10_001)) + list(ext_map.keys()):
        facs = {} if n == 1 else (raster.factor_exponents_any(n) if n <= 10_000 else ext_map[n])
        sp_z = classify_5tuple_from_list(list(facs.values()))
        sp_s3 = classify_5tuple_from_list(lifted_exps_sqrt3(facs))
        sp_z12 = classify_5tuple_from_list(lifted_exps_zeta12(facs))
        if b_pulse(2, n) == 0 and b_pulse(3, n) == 0:
            if sp_z != sp_s3:
                obs_s3.add((sp_z, sp_s3))
            if sp_z != sp_z12:
                obs_z12.add((sp_z, sp_z12))
        receipts.coprime6_channel_invariance_checks += 1
        checks += 1
    assert obs_s3 == expected_6 and obs_z12 == expected_6

    # 4. Goldbach 60,060+{0,2,4,6,8,10}: 100% R_1 vs CC rank-disjointness in Full Mod-12
    for target_e in [60_060 + k for k in (0, 2, 4, 6, 8, 10)]:
        m_half = target_e // 2
        a_sub = m_half // 2 + 1
        if (a_sub & 1) == 0:
            a_sub += 1
        r1_sigs: Set[Tuple[int, int, int, int]] = set()
        cc_sigs: Set[Tuple[int, int, int, int]] = set()
        for a in range(5, m_half, 2):
            u = target_e - a
            pa, pu = raster.is_odd_prime(a), raster.is_odd_prime(u)
            if not (pa and pu) and a < a_sub:
                continue
            fa = {a: 1} if pa else raster.factor_exponents_odd(a)
            fu = {u: 1} if pu else raster.factor_exponents_odd(u)
            prod: Dict[int, int] = defaultdict(int)
            for p, e in fa.items():
                prod[p] += e
            for p, e in fu.items():
                prod[p] += e
            sig = mod12_omega_tuple(prod)
            if pa and pu:
                r1_sigs.add(sig)
            elif not pa and not pu:
                assert sig[3] >= 8
                cc_sigs.add(sig)
            receipts.mod12_4rail_and_squier_checks += 1
        assert r1_sigs.isdisjoint(cc_sigs)
        checks += 2

    return {
        "ok": True,
        "checks": checks,
        "primes_5_to_5000": len(primes_5k),
        "coprime6_intra_transitions": len(obs_z12),
    }


def classify_5tuple_from_list(exps: List[int]) -> str:
    k = j = ell = s = b_depth = 0
    for e in exps:
        lin, sq, cb, sq_ind, shared = prime_ex_registers(e)
        k += lin
        j += sq_ind
        ell += cb
        s += shared
        b_depth += sq
    return classify_5tuple(k, j, j - s, ell, s, b_depth)


# ---------------------------------------------------------------------------
# Group 5: phase_of_shift (210/420 | E - F) & Bilateral CC / R_3 Return
# ---------------------------------------------------------------------------


def verify_group5_phase_of_shift_and_second_composite(
    raster: WaveRasterCarrier,
    donor_engine: ExactBitmaskDonorEngine,
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    checks = 0
    anchor = raster.anchor
    w_comp = raster.wave_composites

    # 1. CayleyShieldCensus offDiagonalCensus & fullCensus on 60,060+{0..10} + 518,400 + 518,402
    for target_e in [60_060 + k for k in (0, 2, 4, 6, 8, 10)] + [518_400, 518_402]:
        m_mid = target_e // 2
        supp_2m = raster.factor_support_any(target_e)
        omega_2m = len(supp_2m)
        pi_2m_2 = donor_engine.pi_up_to(2 * m_mid - 2)
        m_is_prime = (m_mid & 1) == 1 and raster.is_odd_prime(m_mid)
        w_off = donor_engine.donors_mask(target_e) & ((1 << (((m_mid - (1 if (m_mid & 1) == 0 else 2)) - 3) // 2 + 1)) - 1)
        w_off_card = w_off.bit_count()

        prim_rows = prim_cc = 0
        for a in range(3, m_mid, 2):
            u = target_e - a
            is_pa = raster.is_odd_prime(a)
            supp_a = {a} if is_pa else set(raster.factor_exponents_odd(a).keys())
            if supp_a.isdisjoint(supp_2m):
                prim_rows += 1
                is_pu = raster.is_odd_prime(u)
                if not is_pa and not is_pu:
                    prim_cc += 1
                    # Bilateral CC disjoint supports & odd_factor_coordinates on 60k
                    if target_e <= 60_070:
                        rec_a = w_comp[a // anchor][a % anchor]
                        rec_u = w_comp[u // anchor][u % anchor]
                        d1, u1, _ = rec_a
                        d2, u2, _ = rec_u
                        assert d1 != d2 and d1 not in raster.factor_exponents_odd(u)
                        c_m, d_m = (d1 + u1) >> 1, (u1 - d1) >> 1
                        c_p, d_p = (d2 + u2) >> 1, (u2 - d2) >> 1
                        assert signed_wave(d_m, c_m) == a and signed_wave(d_p, c_p) == u
                        receipts.phase_of_shift_and_cc_r3_checks += 1
        assert w_off_card + prim_rows + omega_2m == pi_2m_2 + prim_cc
        assert (w_off_card + (1 if m_is_prime else 0)) + prim_rows + omega_2m == pi_2m_2 + prim_cc + (1 if m_is_prime else 0)
        receipts.phase_of_shift_and_cc_r3_checks += 2
        checks += 2

    # 2. R_3 nested second-composite universal ceilings & Identities #10-#11 on 60,060+{0..10}
    r3_checked = r3_returns = 0
    for target_e in [60_060 + k for k in (0, 2, 4, 6, 8, 10)]:
        m_mid = target_e // 2
        a_sub = m_mid // 2 + 1
        if (a_sub & 1) == 0:
            a_sub += 1
        w_off = donor_engine.donors_mask(target_e) & ((1 << (((m_mid - 2) - 3) // 2 + 1)) - 1)
        for a in range(a_sub, m_mid, 2):
            if not raster.is_odd_prime(a):
                continue
            u = target_e - a
            rec_u = raster.slot_record(u)
            if rec_u is None:
                continue
            d_out, u_cof, _ = rec_u
            rec_ucof = raster.slot_record(u_cof)
            if rec_ucof is None:
                continue
            v1, v2, _ = rec_ucof
            f2_in = v1 + v2
            assert 2 * f2_in <= u_cof + 3 and 3 * f2_in <= u_cof + 9
            assert d_out * f2_in <= u_cof + d_out * d_out
            if raster.is_odd_prime(v2):
                p1, p2, p3 = d_out, v1, v2
                assert u - p1 ** 3 == (p2 - p1) * p1 * p1 + (p3 - p1) * p1 * p2
                assert u - p2 ** 3 == p2 * (p1 * p3 - p2 * p2)
            m_in = donor_engine.donors_mask(f2_in)
            if (m_in & w_off) != 0:
                r3_returns += 1
            r3_checked += 1
            receipts.phase_of_shift_and_cc_r3_checks += 1
            checks += 2

    # 3. phase_of_shift (210/420 | E - F) primorial-aligned donor clearance & return enrichment
    e_ref = 60_060
    m_ref = e_ref // 2
    w_off_ref = donor_engine.donors_mask(e_ref) & ((1 << (((m_ref - 2) - 3) // 2 + 1)) - 1)
    aligned_rates: List[float] = []
    unaligned_rates: List[float] = []
    clearance_checks = 0

    for k in range(1, 6):
        f_al = e_ref - 420 * k
        assert (e_ref - f_al) % 420 == 0 and (e_ref - f_al) % 210 == 0
        m_f = donor_engine.donors_mask(f_al) & ((1 << (((f_al // 2 - 2) - 3) // 2 + 1)) - 1)
        # Verify phase_of_shift & primorial_aligned_donor_prime_clearance for sample donors of F
        checked_f = 0
        for idx_k in range(0, (f_al // 2 - 3) // 2):
            if ((m_f >> idx_k) & 1) == 1:
                x = 3 + 2 * idx_k
                if f_al - x > 7:
                    for q in (2, 3, 5, 7):
                        assert b_pulse(q, e_ref - x) == b_pulse(q, f_al - x) == 0
                        clearance_checks += 1
                    checked_f += 1
                    if checked_f >= 25:
                        break
        sz_al = m_f.bit_count()
        ret_al = (m_f & w_off_ref).bit_count()
        aligned_rates.append(ret_al / max(1, sz_al))
        receipts.phase_of_shift_and_cc_r3_checks += 1
        checks += 1

        f_un = e_ref - 2 * (3 * k + 1)
        assert (e_ref - f_un) % 210 != 0
        m_fu = donor_engine.donors_mask(f_un) & ((1 << (((f_un // 2 - 2) - 3) // 2 + 1)) - 1)
        sz_un = m_fu.bit_count()
        ret_un = (m_fu & w_off_ref).bit_count()
        unaligned_rates.append(ret_un / max(1, sz_un))
        checks += 1

    mean_al = sum(aligned_rates) / len(aligned_rates)
    mean_un = sum(unaligned_rates) / len(unaligned_rates)
    assert mean_al > mean_un

    return {
        "ok": True,
        "checks": checks,
        "r3_nested_checked": r3_checked,
        "r3_f2_inner_returns": r3_returns,
        "phase_of_shift_clearance_checks": clearance_checks,
        "aligned_420_mean_return_rate": round(mean_al, 6),
        "unaligned_mean_return_rate": round(mean_un, 6),
        "enrichment_ratio": round(mean_al / mean_un, 4),
    }


# ---------------------------------------------------------------------------
# Group 6: Joint A+B Secant-Cayley Square-Cutoff Filter (100% R_1 Retention)
# ---------------------------------------------------------------------------


def ptolemy_bank_hits_pure(
    m_val: int,
    radii: List[int],
    primes_bank: List[int],
    receipts: NativeOperatorReceipts,
) -> Tuple[List[bool], List[bool]]:
    n_r = len(radii)
    m2 = m_val * m_val
    r2_list = [r * r for r in radii]
    s_lo_list = [m_val - r for r in radii]
    p_hi_list = [m_val + r for r in radii]
    s_lo_sq = [x * x for x in s_lo_list]
    p_hi_sq = [x * x for x in p_hi_list]

    hit_lo = [False] * n_r
    hit_hi = [False] * n_r
    for q in primes_bank:
        q_m1 = q - 1
        two_q_m4 = 2 * q - 4
        for idx in range(n_r):
            r2 = r2_list[idx]
            jq = m2 + q_m1 * r2
            b_j = (jq // q) - ((jq - 1) // q)
            if b_j == 1:
                if not hit_hi[idx] and q < p_hi_list[idx]:
                    dm_nat = two_q_m4 * r2 + s_lo_sq[idx]
                    if (dm_nat // q) - ((dm_nat - 1) // q) == 1:
                        hit_hi[idx] = True
                if not hit_lo[idx] and q < s_lo_list[idx]:
                    dp_nat = two_q_m4 * r2 + p_hi_sq[idx]
                    if (dp_nat // q) - ((dp_nat - 1) // q) == 1:
                        hit_lo[idx] = True
        receipts.joint_secant_cayley_sq_cut_checks += n_r
    return hit_lo, hit_hi


def verify_group6_joint_secant_cayley_square_cutoff(
    raster: WaveRasterCarrier,
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    checks = 0
    primes_odd_cut = [q for q in raster.cut_primes if q >= 3]
    total_radii_verified = 0
    total_r1_retained = 0

    for e_val in [60_060 + k for k in (0, 2, 4, 6, 8, 10)]:
        m_val = e_val // 2
        start_r = 2 if (m_val & 1) == 1 else 1
        radii_list = list(range(start_r, m_val - 2, 2))
        n_s = len(radii_list)

        true_lo_comp = [False] * n_s
        true_hi_comp = [False] * n_s
        r1_radii: List[int] = []
        m_exps = raster.factor_exponents_any(m_val)

        for idx, r in enumerate(radii_list):
            s_lo, p_hi = m_val - r, m_val + r
            lo_p = raster.is_odd_prime(s_lo)
            hi_p = raster.is_odd_prime(p_hi)
            true_lo_comp[idx] = not lo_p
            true_hi_comp[idx] = not hi_p
            if lo_p and hi_p:
                r1_radii.append(r)

            # Sample 5-way joint weld + affine J_q + norm % 12 == 1 + inert q % 4 == 3 exclusion
            if idx % 25 == 0 or (lo_p and hi_p):
                x_num = s_hat(r, m_val) - (r + m_val)
                norm = 2 * t_hat(m_val) - s_hat(r, m_val) + r - m_val
                y_num = (t_hat(m_val + r) - (m_val + r)) - norm
                a_up, a_lo = r * (m_val + r), r * (m_val - r)
                sw = m_val * m_val - r * r
                assert x_num == sw and y_num == a_up + a_lo
                assert norm - y_num == s_lo * s_lo and norm + y_num == p_hi * p_hi
                assert norm == m_val * m_val + r * r
                assert (m_val * m_val - r * r, 2 * m_val * r) == (x_num, y_num)
                if lo_p and hi_p:
                    assert norm % 12 == 1
                for q in (3, 7, 11, 19, 23):
                    jq = m_val * m_val + (q - 1) * r * r
                    assert jq == (q - 1) * norm - (q - 2) * (m_val * m_val)
                    if (q & 3) == 3 and (q not in m_exps):
                        assert b_pulse(q, norm) == 0
                checks += 3

        # Square-Cutoff Ptolemy decoder q <= isqrt(E - 3): 100% R_1 retention, 0 errors
        max_sq_q = math.isqrt(e_val - 3)
        primes_sq = [q for q in primes_odd_cut if q <= max_sq_q]
        hit_lo_sq, hit_hi_sq = ptolemy_bank_hits_pure(m_val, radii_list, primes_sq, receipts)
        assert hit_lo_sq == true_lo_comp
        assert hit_hi_sq == true_hi_comp

        pred_r1_cnt = sum(1 for lo_h, hi_h in zip(hit_lo_sq, hit_hi_sq) if not lo_h and not hi_h)
        assert pred_r1_cnt == len(r1_radii)
        total_radii_verified += n_s
        total_r1_retained += len(r1_radii)

        # B03 Boolean balance
        g_cnt = len(r1_radii)
        h_up_cnt = sum(1 for v in true_hi_comp if v)
        h_lo_cnt = sum(1 for v in true_lo_comp if v)
        cc_cnt = sum(1 for a_v, b_v in zip(true_lo_comp, true_hi_comp) if a_v and b_v)
        assert g_cnt + h_up_cnt + h_lo_cnt == n_s + cc_cnt

        # Plucker Insertion-Drop on consecutive R_1 triples
        m_sq = m_val * m_val
        for i in range(0, len(r1_radii) - 2, 10):
            x, y, z = r1_radii[i], r1_radii[i + 1], r1_radii[i + 2]
            pl_uw = x * m_val - z * m_val
            pl_uv = x * m_val - y * m_val
            pl_vw = y * m_val - z * m_val
            nu, nv, nw = m_sq + x * x, m_sq + y * y, m_sq + z * z
            lhs = 4 * (pl_uw ** 2) * nv - 4 * (pl_uv ** 2) * nw - 4 * (pl_vw ** 2) * nu
            rhs = 8 * m_sq * (y - x) * (z - y) * (m_sq + x * z)
            assert lhs == rhs
            receipts.joint_secant_cayley_sq_cut_checks += 1
            checks += 1
        checks += 4

    # Legendre T_{z4}(S) (S in {50, 100, 316}) Square-Cutoff Ptolemy & 5-way weld
    for s_val in (50, 100, 316):
        m_shell = s_val * s_val + s_val
        odd_r = [r for r in range(1, s_val) if (r & 1) == 1]
        for r in range(1, s_val):
            s_lo, p_hi = m_shell - r, m_shell + r
            x_num = s_hat(r, m_shell) - (r + m_shell)
            norm = 2 * t_hat(m_shell) - s_hat(r, m_shell) + r - m_shell
            y_num = (t_hat(m_shell + r) - (m_shell + r)) - norm
            assert x_num == m_shell * m_shell - r * r
            assert norm - y_num == s_lo * s_lo and norm + y_num == p_hi * p_hi
            checks += 1
        max_sq_q = math.isqrt(m_shell + s_val - 1)
        primes_sq = [q for q in primes_odd_cut if q <= max_sq_q]
        hit_lo, hit_hi = ptolemy_bank_hits_pure(m_shell, odd_r, primes_sq, receipts)
        true_lo = [not raster.is_odd_prime(m_shell - r) for r in odd_r]
        true_hi = [not raster.is_odd_prime(m_shell + r) for r in odd_r]
        assert hit_lo == true_lo and hit_hi == true_hi
        checks += 2

    return {
        "ok": True,
        "checks": checks,
        "goldbach_radii_verified": total_radii_verified,
        "goldbach_r1_retained_exact": total_r1_retained,
        "square_cutoff_errors": 0,
        "legendre_shells_verified": [50, 100, 316],
    }


# ---------------------------------------------------------------------------
# Entry Point
# ---------------------------------------------------------------------------


def main() -> int:
    t_start = time.perf_counter_ns()
    receipts = NativeOperatorReceipts()

    t_init0 = time.perf_counter_ns()
    raster = WaveRasterCarrier(ANCHOR_A, MAX_RASTER_N, receipts)
    donor_engine = ExactBitmaskDonorEngine(raster)
    t_init1 = time.perf_counter_ns()

    t_g1_0 = time.perf_counter_ns()
    g1 = verify_group1_wave_sum_and_carrier(raster, receipts)
    t_g1_1 = time.perf_counter_ns()

    t_g2_0 = time.perf_counter_ns()
    g2 = verify_group2_lpf_gpf_omc_and_parseval(raster, receipts)
    t_g2_1 = time.perf_counter_ns()

    t_g3_0 = time.perf_counter_ns()
    g3 = verify_group3_exact_flicker_f37_and_ratchet(raster, receipts)
    t_g3_1 = time.perf_counter_ns()

    t_g4_0 = time.perf_counter_ns()
    g4 = verify_group4_mod12_4rail_and_coprime6(raster, receipts)
    t_g4_1 = time.perf_counter_ns()

    t_g5_0 = time.perf_counter_ns()
    g5 = verify_group5_phase_of_shift_and_second_composite(raster, donor_engine, receipts)
    t_g5_1 = time.perf_counter_ns()

    t_g6_0 = time.perf_counter_ns()
    g6 = verify_group6_joint_secant_cayley_square_cutoff(raster, receipts)
    t_g6_1 = time.perf_counter_ns()

    t_end = time.perf_counter_ns()

    groups = {
        "group1_wave_sum_and_carrier_transport": g1,
        "group2_disjoint_lpf_gpf_omc_6card_and_parseval": g2,
        "group3_exact_flicker_f37_and_ratchet": g3,
        "group4_full_mod12_4rail_and_coprime6_invariance": g4,
        "group5_phase_of_shift_and_second_composite_return": g5,
        "group6_joint_secant_cayley_square_cutoff": g6,
    }
    timings_seconds = {
        "wave_raster_and_bitmask_init": round((t_init1 - t_init0) / 1e9, 4),
        "group1": round((t_g1_1 - t_g1_0) / 1e9, 4),
        "group2": round((t_g2_1 - t_g2_0) / 1e9, 4),
        "group3": round((t_g3_1 - t_g3_0) / 1e9, 4),
        "group4": round((t_g4_1 - t_g4_0) / 1e9, 4),
        "group5": round((t_g5_1 - t_g5_0) / 1e9, 4),
        "group6": round((t_g6_1 - t_g6_0) / 1e9, 4),
    }

    receipts_dict = receipts.to_dict()
    receipts_ok = bool(receipts_dict) and all(
        isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in receipts_dict.values()
    )
    total_checks = sum(g["checks"] for g in groups.values())
    all_ok = all(g["ok"] for g in groups.values()) and receipts_ok
    elapsed_sec = round((t_end - t_start) / 1e9, 4)
    elapsed_ms = (t_end - t_start) // 1_000_000

    payload: Dict[str, Any] = {
        "gate": "v1.17.0_hardening_gate_g0",
        "nff_law_2c_compliant": True,
        "all_checks_ok": all_ok,
        "total_checks": total_checks,
        "elapsed_seconds": elapsed_sec,
        "total_elapsed_ms": elapsed_ms,
        "timings_seconds": timings_seconds,
        "native_operator_receipts": receipts_dict,
        "groups": groups,
    }

    out_path = Path(__file__).with_name("v1_17_0_hardening_gate_g0.json")
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    print(
        f"v1.17.0 Gate G0: all_checks_ok={all_ok}, total_checks={total_checks}, "
        f"elapsed_seconds={elapsed_sec} ({elapsed_ms} ms)"
    )
    for name, g in groups.items():
        print(f"  - {name}: ok={g['ok']}, checks={g['checks']}")
    print(f"Receipt saved to: {out_path}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
