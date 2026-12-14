#!/usr/bin/env python3
"""
Run 10 Worker W4 (`R4`) — Integer-Plucker M9 One-Level Density Bridge,
Uncapped I x I / C x C Decomposition, Complex Non-Integer Gamorial Gamma(1+w) x FPSK
& Silo-A x Silo-B C1 / C2 Conditioning Stress Tests.

Strict NFF-LAW-2c & NFF-LAW-2c+ Compliance:
  - Delivered strictly inside `ExactFlickerTheorem/research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/`.
  - Zero edits to `.lean`, `lakefile.toml`, `Tracking/**`, canonical `#001`--`#152`, or prior runs.
  - Zero `sympy`, `csv`, `math.gcd`, `np.gcd`, 3-arg `pow`, variable-step slices, flat `lpf`/`spf` tables.
  - Uses genuine division-difference pulses `b_pulse_z` / `b_pulse_gauss` and live `#013`
    `(t_wave, r_slot, u_cof, rem)` prefix-to-tail Flicker transport (`WaveRasterCarrier`)
    plus `FPSKRowClock` 2D grid coordinates.
  - Deterministic byte-identical `"results"` across fresh runs (`OPENBLAS_NUM_THREADS=1`).
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import math
from pathlib import Path
import time
from typing import Dict, List, Optional, Tuple

from mpmath import mp
import numpy as np

Int2 = Tuple[int, int]

LAB_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = LAB_DIR / "receipt_r10_w4.json"

# Prime ceiling covers K=80, alpha=1.45 -> 80^2.9 = 330,571.6 with zero truncation cap.
P_MAX_UNCAPPED = 350_000
ANCHOR_FACT_6 = 720


@dataclass
class NativeOperatorReceipts:
    b_pulse_z_calls: int = 0
    b_pulse_gauss_calls: int = 0
    wave_shear_live_carrier_checks: int = 0
    fpsk_row_clock_checks: int = 0
    bandpass_2d_checks: int = 0
    plucker_m9_pair_checks: int = 0
    crescent_085_checks: int = 0
    gamorial_model_b_checks: int = 0
    silo_ab_conditioning_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        out = {
            "b_pulse_z_calls": int(self.b_pulse_z_calls),
            "b_pulse_gauss_calls": int(self.b_pulse_gauss_calls),
            "wave_shear_live_carrier_checks": int(self.wave_shear_live_carrier_checks),
            "fpsk_row_clock_checks": int(self.fpsk_row_clock_checks),
            "bandpass_2d_checks": int(self.bandpass_2d_checks),
            "plucker_m9_pair_checks": int(self.plucker_m9_pair_checks),
            "crescent_085_checks": int(self.crescent_085_checks),
            "gamorial_model_b_checks": int(self.gamorial_model_b_checks),
            "silo_ab_conditioning_checks": int(self.silo_ab_conditioning_checks),
        }
        for k, v in out.items():
            assert isinstance(v, int) and not isinstance(v, bool) and v > 0, f"Invalid receipt {k}={v}"
        return out


# ---------------------------------------------------------------------------
# Pure-EFT Division-Difference Pulses, Bezout & #013 Wave-0 -> Wave-t Carrier
# ---------------------------------------------------------------------------


def b_pulse_z(v: int, m: int) -> int:
    """Exact integer divisibility pulse on Z for v >= 1: 1 iff v | m else 0."""
    return (m // v) - ((m - 1) // v)


def gauss_norm(z: Int2) -> int:
    return z[0] * z[0] + z[1] * z[1]


def gauss_mul(a: Int2, b: Int2) -> Int2:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gauss_conj(z: Int2) -> Int2:
    return (z[0], -z[1])


def b_pulse_gauss(pi: Int2, alpha: Int2) -> int:
    """Exact 2D Gaussian divisibility pulse (`bPulseGauss`)."""
    n_pi = gauss_norm(pi)
    prod = gauss_mul(alpha, gauss_conj(pi))
    return b_pulse_z(n_pi, prod[0]) * b_pulse_z(n_pi, prod[1])


def bezout_pos(x: int, y: int) -> Tuple[int, int, int]:
    """Extended Bezout algorithm (`_bezout_pos` style, zero stdlib gcd / Euclidean mod-swap)."""
    old_r, r = abs(x), abs(y)
    old_s, s = (1 if x >= 0 else -1), 0
    old_t, t = 0, (1 if y >= 0 else -1)
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t


def owners_through_pulse(limit: int, receipts: NativeOperatorReceipts) -> List[int]:
    """Pure `b_pulse_z` small-prime generator up to `limit` (Square Cutoff)."""
    small: List[int] = []
    primes: List[int] = []
    for n in range(2, limit + 1):
        hit = False
        for q in small:
            if q * q > n:
                break
            receipts.b_pulse_z_calls += 1
            if b_pulse_z(q, n) == 1:
                hit = True
                break
        if not hit:
            primes.append(n)
            if n * n <= limit:
                small.append(n)
    return primes


def lower_wave_phase_f37(anchor: int, p: int, r_slot: int) -> int:
    """F37 phase-shift law `beta(r) = -r * A^{-1} mod p` via `bezout_pos` (for gcd(A, p) = 1)."""
    g, inv_a, _ = bezout_pos(anchor, p)
    assert g == 1
    inv_a = inv_a % p
    assert (anchor * inv_a) % p == 1
    return ((-r_slot) * inv_a) % p


def verify_wave_shear_witness(
    anchor: int,
    t_wave: int,
    r_slot: int,
    d: int,
    u_cof: int,
    rem: int,
    receipts: NativeOperatorReceipts,
) -> None:
    """Verify #013 WaveShearQuotientWitness equality: A * t_wave + r_slot == d * u_cof + rem."""
    assert 1 <= anchor
    assert 1 <= d
    assert 0 <= r_slot < anchor
    assert 0 <= rem < d
    assert anchor * t_wave + r_slot == d * u_cof + rem
    receipts.wave_shear_live_carrier_checks += 1


class WaveRasterCarrier:
    """
    Exact #013 `(t_wave, r_slot, u_cof, rem)` prefix-to-tail RASTER carrier at master anchor `A = 720`.
    Freezes Wave-0 `[1, 720)` coprime slots and transports composite ownership across Wave-t (`t >= 1`)
    via F37 phase shifts and `b_pulse_z` verification (Square Cutoff `q <= isqrt(max_n)`).
    """

    def __init__(self, anchor: int, max_n: int, receipts: NativeOperatorReceipts) -> None:
        self.anchor = anchor
        self.max_n = max_n
        self.t_max = max_n // anchor
        self.cut_primes = owners_through_pulse(math.isqrt(max_n), receipts)
        self.wave0_odd_slots = [r for r in range(1, anchor, 2)]
        self.wave0_coprime_slots = [
            r
            for r in self.wave0_odd_slots
            if b_pulse_z(2, r) == 0 and b_pulse_z(3, r) == 0 and b_pulse_z(5, r) == 0
        ]
        self.wave_composites: List[Dict[int, Tuple[int, int, int]]] = [
            {} for _ in range(self.t_max + 1)
        ]
        self._propagate(receipts)

    def _propagate(self, receipts: NativeOperatorReceipts) -> None:
        a = self.anchor
        max_n = self.max_n
        wave_comp = self.wave_composites

        # Mark 3-multiples and 5-multiples inside Wave-0 odd slots via b_pulse_z
        for r_slot in self.wave0_odd_slots:
            if b_pulse_z(3, r_slot) == 1:
                for t_w in range(0, self.t_max + 1):
                    x = a * t_w + r_slot
                    if x > max_n:
                        break
                    if x >= 9:
                        assert b_pulse_z(3, x) == 1
                        u_cof = x // 3
                        verify_wave_shear_witness(a, t_w, r_slot, 3, u_cof, 0, receipts)
                        wave_comp[t_w][r_slot] = (3, u_cof, 0)
            elif b_pulse_z(5, r_slot) == 1:
                for t_w in range(0, self.t_max + 1):
                    x = a * t_w + r_slot
                    if x > max_n:
                        break
                    if x >= 25:
                        assert b_pulse_z(5, x) == 1
                        u_cof = x // 5
                        verify_wave_shear_witness(a, t_w, r_slot, 5, u_cof, 0, receipts)
                        wave_comp[t_w][r_slot] = (5, u_cof, 0)

        # Prefix-to-tail transport on Wave-0 coprime slots for q >= 7
        for q in self.cut_primes:
            if q <= 5:
                continue
            q_sq = q * q
            stride_a_q = a * q
            for r_slot in self.wave0_coprime_slots:
                beta = lower_wave_phase_f37(a, q, r_slot)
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
                    if r_slot not in wave_comp[t_w]:
                        receipts.b_pulse_z_calls += 1
                        assert b_pulse_z(q, x) == 1
                        u_cof = x // q
                        verify_wave_shear_witness(a, t_w, r_slot, q, u_cof, 0, receipts)
                        wave_comp[t_w][r_slot] = (q, u_cof, 0)
                    t_w += q

    def is_odd_prime(self, x: int) -> bool:
        if x < 3 or (x & 1) == 0:
            return False
        return (x % self.anchor) not in self.wave_composites[x // self.anchor]

    def odd_primes_up_to(self, limit: int) -> List[int]:
        out: List[int] = []
        t_lim = min(self.t_max, limit // self.anchor)
        for t_w in range(t_lim + 1):
            base = self.anchor * t_w
            comp_t = self.wave_composites[t_w]
            for r_slot in self.wave0_odd_slots:
                if r_slot in comp_t:
                    continue
                x = base + r_slot
                if 3 <= x <= limit:
                    out.append(x)
        return out


# ---------------------------------------------------------------------------
# 2D Gaussian FPSKRowClock & bandpass2D
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class FPSKRowClock:
    row_step: int
    period: int
    slope: int

    @classmethod
    def from_divisor(cls, d: Int2, receipts: NativeOperatorReceipts) -> "FPSKRowClock":
        a, b = d
        assert a != 0 or b != 0
        if a == 0:
            g = abs(b)
        elif b == 0:
            g = abs(a)
        else:
            g, _, _ = bezout_pos(a, b)
        u, v = a // g, b // g
        q = u * u + v * v
        period = g * q
        if q == 1:
            slope = 0
        else:
            g_vq, s_inv, _ = bezout_pos(v, q)
            assert g_vq == 1
            slope = (u * s_inv) % q
        x_row = (slope * g) % period
        receipts.b_pulse_gauss_calls += 2
        assert b_pulse_gauss(d, (x_row, g)) == 1
        assert b_pulse_gauss(d, (x_row + period, g)) == 1
        assert period * g == gauss_norm(d)
        receipts.fpsk_row_clock_checks += 1
        return cls(g, period, slope)

    def depth_pulse_2d(self, x: int, y: int) -> int:
        if b_pulse_z(self.row_step, y) == 0:
            return 0
        return b_pulse_z(self.period, x - self.slope * y)

    def w_orth_2d(self, x: int, y: int) -> int:
        if b_pulse_z(self.row_step, y) == 0:
            return -1
        return (self.period - 1) if b_pulse_z(self.period, x - self.slope * y) == 1 else -1


def bandpass_2d(n_pi: int, clk_e: FPSKRowClock, clk_prev: FPSKRowClock, x: int, y: int) -> int:
    """Exact `ComplexExactFlickerDeRehydratorAndTimingOffsetsBridge.bandpass2D`."""
    return n_pi * clk_e.depth_pulse_2d(x, y) - clk_prev.depth_pulse_2d(x, y)


def build_split_prime_lattice(
    carrier: WaveRasterCarrier,
    max_p: int,
    receipts: NativeOperatorReceipts,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, List[int]]:
    """
    Build exact split Gaussian primes `p = a^2 + b^2 ≡ 1 (mod 4)` (`0 < b < a`) up to `max_p`
    using the live `#013` `WaveRasterCarrier`, verifying 100% agreement with `p ≡ 1 (4)` odd primes
    and checking `FPSKRowClock` + conjugate mirror symmetry on the leading shell.
    """
    odd_ps = carrier.odd_primes_up_to(max_p)
    split_1mod4 = [p for p in odd_ps if (p & 3) == 1]

    rows: List[Tuple[int, int, int]] = []
    a_max = math.isqrt(max_p)
    for a in range(2, a_max + 1):
        b_lim = min(a - 1, math.isqrt(max_p - a * a))
        for b in range(1, b_lim + 1):
            if ((a ^ b) & 1) == 0:
                continue
            p_cand = a * a + b * b
            if carrier.is_odd_prime(p_cand):
                rows.append((p_cand, a, b))

    rows.sort()
    assert len(rows) == len(split_1mod4), f"Split lattice mismatch {len(rows)} != {len(split_1mod4)}"
    for (p_lat, a, b), p_ref in zip(rows, split_1mod4):
        assert p_lat == p_ref
        assert a * a + b * b == p_lat

    # Verify FPSKRowClock conjugate mirror & bandpass2D three-state law on first 40 split primes
    for p_lat, a, b in rows[:40]:
        clk_1 = FPSKRowClock.from_divisor((a, b), receipts)
        clk_c = FPSKRowClock.from_divisor((a, -b), receipts)
        assert clk_1.row_step == 1 and clk_1.period == p_lat
        assert clk_1.slope + clk_c.slope == p_lat
        # Verify 2D grid coordinates at row y=1 and y=2
        assert clk_1.w_orth_2d(clk_1.slope, 1) == p_lat - 1
        assert clk_1.w_orth_2d((clk_1.slope + 1) % p_lat, 1) == -1
        receipts.b_pulse_gauss_calls += 1
        assert b_pulse_gauss((a, b), (clk_1.slope, 1)) == 1

    # Verify bandpass2D three-state law on pi=(2,1) (N=5), (3,2) (N=13)
    for pi in ((2, 1), (3, 2)):
        n_pi = gauss_norm(pi)
        clk_0 = FPSKRowClock.from_divisor((1, 0), receipts)
        clk_1 = FPSKRowClock.from_divisor(pi, receipts)
        clk_2 = FPSKRowClock.from_divisor(gauss_mul(pi, pi), receipts)
        for x in range(-4, 5):
            for y in range(-4, 5):
                bp1 = bandpass_2d(n_pi, clk_1, clk_0, x, y)
                bp2 = bandpass_2d(n_pi, clk_2, clk_1, x, y)
                assert bp1 in (n_pi - 1, -1, 0)
                assert bp2 in (n_pi - 1, -1, 0)
                receipts.bandpass_2d_checks += 1

    arr = np.array(rows, dtype=np.int64)
    return arr[:, 0], arr[:, 1], arr[:, 2], odd_ps


# ---------------------------------------------------------------------------
# Section 1: Integer-Plucker M9 One-Level Density & Uncapped I x I / C x C
# ---------------------------------------------------------------------------


def _hann_avg_arr(K: int, phi: np.ndarray) -> np.ndarray:
    """Exact smooth Hann average `sum_{k=1}^K w_k 2 cos(k phi)` matching `hannFamilyAvg`."""
    N = K + 1

    def dsum(x: np.ndarray) -> np.ndarray:
        sh = np.sin(0.5 * x)
        out = np.empty_like(x, dtype=np.float64)
        near = np.abs(sh) < 1e-12
        out[~near] = np.sin((K + 0.5) * x[~near]) / sh[~near] - 1.0
        if np.any(near):
            out[near] = np.where(np.cos(x[near]) > 0.0, 2.0 * K, (-2.0 if K % 2 == 1 else 0.0))
        return out

    return (dsum(phi) - 0.5 * (dsum(phi + 2.0 * math.pi / N) + dsum(phi - 2.0 * math.pi / N))) / N


def analyze_plucker_and_sectors_for_k_alpha(
    K: int,
    alpha: float,
    p_all: np.ndarray,
    a_all: np.ndarray,
    b_all: np.ndarray,
    compute_dyadic: bool,
    receipts: NativeOperatorReceipts,
) -> Dict[str, object]:
    """
    Uncapped integer-Plucker pair-sum evaluation at `(K, alpha)` (`cutoff = int(K^{2 alpha})`)
    with exact `I x I` / `C x C` difference-angle vs. sum-angle decomposition.
    """
    scale = 2.0 * math.log(K)
    cutoff = int(math.exp(alpha * scale))
    assert cutoff <= int(p_all[-1]), f"Uncapped requirement violated: {cutoff} > {p_all[-1]}"

    mask = p_all <= cutoff
    p = p_all[mask]
    a = a_all[mask]
    b = b_all[mask]
    n_p = len(p)

    pf = p.astype(np.float64)
    af = a.astype(np.float64)
    bf = b.astype(np.float64)
    phi = 4.0 * np.arctan2(bf, af)
    c = (np.log(pf) / (np.sqrt(pf) * scale)) * (1.0 + np.cos(math.pi * np.log(pf) / (alpha * scale)))

    ks = np.arange(1, K + 1, dtype=np.float64)
    wk = np.sin(math.pi * ks / (K + 1)) ** 2
    wk_norm = wk / np.sum(wk)

    cs = np.cos(np.outer(ks, phi))
    sn = np.sin(np.outer(ks, phi))
    reference_sq_minus_diag = float(wk_norm @ ((cs @ c) ** 2 - (cs * cs) @ (c * c)))

    complete = (a ** 4 + b ** 4) > (6 * (a ** 2) * (b ** 2))
    dyadic_idx = np.floor(np.log2(pf)).astype(np.int64)
    max_dyad = int(np.max(dyadic_idx))
    min_dyad = int(np.min(dyadic_idx))

    # Blockwise exact upper-triangular accumulation (i < j) to handle K=80, n_p ~ 14,200 with low RAM
    blk = 256
    signed_total = 0.0
    abs_total = 0.0
    signed_near = 0.0
    abs_near = 0.0
    near_pairs = 0
    total_pairs = n_p * (n_p - 1) // 2

    # Sector accumulators: CC, II, cross
    sec_stats: Dict[str, Dict[str, float]] = {
        key: {"count": 0, "diff": 0.0, "sum": 0.0, "signed": 0.0, "abs_diff": 0.0, "abs_sum": 0.0, "abs_signed": 0.0, "near_signed": 0.0, "near_abs": 0.0, "near_count": 0}
        for key in ("CC", "II", "cross")
    }

    dyadic_band_rows: Dict[int, Dict[str, float]] = {}
    if compute_dyadic:
        for d_idx in range(min_dyad, max_dyad + 1):
            dyadic_band_rows[d_idx] = {
                "band_lo": int(2 ** d_idx),
                "band_hi": int(2 ** (d_idx + 1) - 1),
                "CC_count": 0,
                "CC_diff": 0.0,
                "CC_sum": 0.0,
                "CC_signed": 0.0,
                "CC_abs": 0.0,
                "II_count": 0,
                "II_diff": 0.0,
                "II_sum": 0.0,
                "II_signed": 0.0,
                "II_abs": 0.0,
            }

    cs_w = cs.T * wk_norm[None, :]  # (n_p, K)
    sn_w = sn.T * wk_norm[None, :]  # (n_p, K)
    k2 = np.int64(K * K)

    for b0 in range(0, n_p, blk):
        b1 = min(n_p, b0 + blk)
        if b0 + 1 >= n_p:
            break
        # Block against j > b0
        j0 = b0
        cc_blk = cs_w[b0:b1] @ cs[:, j0:]  # (b1-b0, n_p-j0)
        ss_blk = sn_w[b0:b1] @ sn[:, j0:]
        ci = c[b0:b1][:, None]
        cj = c[j0:][None, :]
        c_prod = ci * cj
        diff_blk = c_prod * (cc_blk + ss_blk)
        summ_blk = c_prod * (cc_blk - ss_blk)
        pair_blk = diff_blk + summ_blk

        # Upper-triangular mask: (b0 + r) < (j0 + col)
        row_idx = np.arange(b0, b1)[:, None]
        col_idx = np.arange(j0, n_p)[None, :]
        tri_mask = col_idx > row_idx

        # Exact integer Plucker test: K^2 * (a_i b_j - a_j b_i)^2 <= 4 * p_i * p_j
        ai = a[b0:b1][:, None]
        bi = b[b0:b1][:, None]
        aj = a[j0:][None, :]
        bj = b[j0:][None, :]
        pi_i = p[b0:b1][:, None]
        pj_j = p[j0:][None, :]
        det = ai * bj - aj * bi
        near_blk = (k2 * (det * det) <= 4 * pi_i * pj_j) & tri_mask

        p_tri = pair_blk[tri_mask]
        signed_total += float(np.sum(p_tri))
        abs_total += float(np.sum(np.abs(p_tri)))
        p_near = pair_blk[near_blk]
        signed_near += float(np.sum(p_near))
        abs_near += float(np.sum(np.abs(p_near)))
        near_pairs += int(np.sum(near_blk))

        ci_comp = complete[b0:b1][:, None]
        cj_comp = complete[j0:][None, :]
        m_cc = tri_mask & ci_comp & cj_comp
        m_ii = tri_mask & (~ci_comp) & (~cj_comp)
        m_cr = tri_mask & (ci_comp != cj_comp)

        for key, m_sec in (("CC", m_cc), ("II", m_ii), ("cross", m_cr)):
            if np.any(m_sec):
                d_v = diff_blk[m_sec]
                s_v = summ_blk[m_sec]
                p_v = pair_blk[m_sec]
                st = sec_stats[key]
                st["count"] += int(p_v.size)
                st["diff"] += float(np.sum(d_v))
                st["sum"] += float(np.sum(s_v))
                st["signed"] += float(np.sum(p_v))
                st["abs_diff"] += float(np.sum(np.abs(d_v)))
                st["abs_sum"] += float(np.sum(np.abs(s_v)))
                st["abs_signed"] += float(np.sum(np.abs(p_v)))
                mn_sec = m_sec & near_blk
                if np.any(mn_sec):
                    pn = pair_blk[mn_sec]
                    st["near_count"] += int(pn.size)
                    st["near_signed"] += float(np.sum(pn))
                    st["near_abs"] += float(np.sum(np.abs(pn)))

        if compute_dyadic:
            # Bin each pair by max(dyadic_idx(p_i), dyadic_idx(p_j)) == dyadic_idx(p_j) since p is sorted!
            dj_row = dyadic_idx[j0:][None, :]
            for d_idx in range(min_dyad, max_dyad + 1):
                in_band = dj_row == d_idx
                if not np.any(in_band):
                    continue
                m_cc_d = m_cc & in_band
                if np.any(m_cc_d):
                    row_d = dyadic_band_rows[d_idx]
                    row_d["CC_count"] += int(np.sum(m_cc_d))
                    row_d["CC_diff"] += float(np.sum(diff_blk[m_cc_d]))
                    row_d["CC_sum"] += float(np.sum(summ_blk[m_cc_d]))
                    row_d["CC_signed"] += float(np.sum(pair_blk[m_cc_d]))
                    row_d["CC_abs"] += float(np.sum(np.abs(pair_blk[m_cc_d])))
                m_ii_d = m_ii & in_band
                if np.any(m_ii_d):
                    row_d = dyadic_band_rows[d_idx]
                    row_d["II_count"] += int(np.sum(m_ii_d))
                    row_d["II_diff"] += float(np.sum(diff_blk[m_ii_d]))
                    row_d["II_sum"] += float(np.sum(summ_blk[m_ii_d]))
                    row_d["II_signed"] += float(np.sum(pair_blk[m_ii_d]))
                    row_d["II_abs"] += float(np.sum(np.abs(pair_blk[m_ii_d])))

    assert abs(signed_total - reference_sq_minus_diag) <= 1e-10, (
        f"Pair sum mismatch K={K}, alpha={alpha}: {signed_total} vs {reference_sq_minus_diag}"
    )
    assert (
        sec_stats["CC"]["count"] + sec_stats["II"]["count"] + sec_stats["cross"]["count"]
        == total_pairs
    )
    receipts.plucker_m9_pair_checks += 1

    cc_signed = sec_stats["CC"]["signed"]
    ii_signed = sec_stats["II"]["signed"]
    ii_over_cc_signed = ii_signed / cc_signed if abs(cc_signed) > 1e-15 else None
    ii_over_cc_mag = abs(ii_signed) / abs(cc_signed) if abs(cc_signed) > 1e-15 else None
    ii_over_cc_abs = (
        sec_stats["II"]["abs_signed"] / sec_stats["CC"]["abs_signed"]
        if sec_stats["CC"]["abs_signed"] > 1e-15
        else None
    )

    # Boundary-gap diagnostics in C vs I: sin(theta) = b/sqrt(p) vs sin(pi/4 - theta) = (a-b)/sqrt(2p)
    c_mask_c = complete
    c_mask_i = ~complete
    phi_c = phi[c_mask_c]
    phi_i = phi[c_mask_i]
    c_c = c[c_mask_c]
    c_i = c[c_mask_i]
    # Sector diagonal & linear weights
    mean_phi_c = float(np.mean(phi_c)) if phi_c.size else 0.0
    mean_phi_i = float(np.mean(phi_i)) if phi_i.size else 0.0
    sum_c_in_C = float(np.sum(c_c))
    sum_c_in_I = float(np.sum(c_i))
    mean_hann_C_self = float(
        wk_norm @ ((np.cos(np.outer(ks, phi_c)) @ c_c) ** 2)
    ) if phi_c.size else 0.0
    mean_hann_I_self = float(
        wk_norm @ ((np.cos(np.outer(ks, phi_i)) @ c_i) ** 2)
    ) if phi_i.size else 0.0

    res = {
        "K": int(K),
        "alpha": float(alpha),
        "cutoff": int(cutoff),
        "uncapped_K_pow_2alpha": float(math.exp(alpha * scale)),
        "split_primes_count": int(n_p),
        "C_count": int(np.sum(c_mask_c)),
        "I_count": int(np.sum(c_mask_i)),
        "total_pairs": int(total_pairs),
        "near_pairs_plucker": int(near_pairs),
        "near_pair_fraction": float(near_pairs / total_pairs) if total_pairs > 0 else 0.0,
        "signed_total": float(signed_total),
        "signed_near": float(signed_near),
        "signed_share": float(signed_near / signed_total) if abs(signed_total) > 1e-15 else 0.0,
        "abs_total": float(abs_total),
        "abs_near": float(abs_near),
        "abs_share": float(abs_near / abs_total) if abs_total > 1e-15 else 0.0,
        "sectors": sec_stats,
        "II_over_CC_signed_ratio": ii_over_cc_signed,
        "II_over_CC_net_magnitude_ratio": ii_over_cc_mag,
        "II_over_CC_abs_pair_ratio": ii_over_cc_abs,
        "sector_weight_diagnostics": {
            "sum_c_C": sum_c_in_C,
            "sum_c_I": sum_c_in_I,
            "mean_phi_C": mean_phi_c,
            "mean_phi_I": mean_phi_i,
            "C_2nd_moment_with_diag": mean_hann_C_self,
            "I_2nd_moment_with_diag": mean_hann_I_self,
        },
    }
    if compute_dyadic:
        res["dyadic_bands"] = [
            dyadic_band_rows[d_idx]
            for d_idx in sorted(dyadic_band_rows)
            if dyadic_band_rows[d_idx]["CC_count"] > 0 or dyadic_band_rows[d_idx]["II_count"] > 0
        ]
    return res


def analyze_m9_one_level_bridge(
    K: int,
    alpha: float,
    p_all: np.ndarray,
    a_all: np.ndarray,
    b_all: np.ndarray,
    odd_ps: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, object]:
    """
    Exact `KatzSarnakGRH8SymplecticFamilyBridge.BeyondWaxmanFPSKRestorationContract` (`M9`):
    1) 1-level split channel `C.splitOffDiagHann K alpha` (linear in `c_p^{Wax}`)
       at canonical scale `X_can = exp(alpha * L_avg)` (matched 2D theta scale `X_alpha = pi * X_can`),
    2) Inert `q^2` (`p % 4 == 3`) + ramified `p=2` + higher-power channel `C.inertAndPowDiag`,
    3) Exact `waxman_beyond_one_band_variance_bridge` (`E_Hann[S_split^2] = Diag + OffDiag`)
       with Plucker-band share of the centered/uncentered variance.
    """
    L_vals = [2.0 * (math.log(2 * k + 0.5) - math.log(math.pi)) for k in range(1, K + 1)]
    L_avg = sum(L_vals) / K
    alpha_thresh = 2.0 * math.log(2.0 * K / math.pi) / L_avg  # ~ 1 + 2 / L_avg (R6-GUARD-KS2)
    X_can = math.exp(alpha * L_avg)
    X_alpha = math.pi * X_can
    n_req = int(X_can) + 2
    assert n_req <= int(p_all[-1]), f"M9 n_req={n_req} exceeds p_max={p_all[-1]}"

    ks = np.arange(1, K + 1, dtype=np.float64)
    wk = np.sin(math.pi * ks / (K + 1)) ** 2
    wk_norm = wk / np.sum(wk)

    # Split p^1 channel
    m_sp = p_all <= n_req
    ps_sp = p_all[m_sp].astype(np.float64)
    as_sp = a_all[m_sp]
    bs_sp = b_all[m_sp]
    ths_sp = np.arctan2(bs_sp.astype(np.float64), as_sp.astype(np.float64))
    phi_sp = 4.0 * ths_sp
    lps_sp = np.log(ps_sp)
    w_fejer = np.maximum(0.0, 1.0 - (lps_sp / L_avg) / alpha)
    c_wax = -(2.0 / L_avg) * (lps_sp / np.sqrt(ps_sp)) * w_fejer

    hann_cos_1 = _hann_avg_arr(K, phi_sp)  # sum w_k * 2 cos(4 k theta_p)
    split_p1_1level = float(np.sum(c_wax * hann_cos_1))

    # Split p^2 & p^m (m >= 3)
    split_p2_1level = 0.0
    higher_pow_1level = 0.0
    m_p2 = ps_sp * ps_sp <= n_req
    if np.any(m_p2):
        p2s = ps_sp[m_p2]
        lp2 = lps_sp[m_p2]
        w2 = np.maximum(0.0, 1.0 - (2.0 * lp2 / L_avg) / alpha)
        split_p2_1level = float(
            np.sum(-(2.0 / L_avg) * (lp2 / p2s) * w2 * _hann_avg_arr(K, 2.0 * phi_sp[m_p2]))
        )
    m_p3 = (ps_sp ** 3) <= n_req
    for p_val, ph_val in zip(ps_sp[m_p3], phi_sp[m_p3]):
        lp_v = math.log(p_val)
        pm = p_val ** 3
        m_exp = 3
        while pm <= n_req:
            wm = max(0.0, 1.0 - (m_exp * lp_v / L_avg) / alpha)
            if wm > 0.0:
                cm = float(_hann_avg_arr(K, np.array([m_exp * ph_val]))[0])
                higher_pow_1level += -(2.0 / L_avg) * (cm * lp_v / math.sqrt(pm)) * wm
            pm *= p_val
            m_exp += 1

    # Inert q^2 & q^{2e} (q % 4 == 3)
    q_lim = math.isqrt(n_req)
    inert_qs = np.array([q for q in odd_ps if q <= q_lim and (q & 3) == 3], dtype=np.float64)
    inert_q2 = 0.0
    if inert_qs.size > 0:
        lqs = np.log(inert_qs)
        w_q2 = np.maximum(0.0, 1.0 - (2.0 * lqs / L_avg) / alpha)
        inert_q2 = float(np.sum(-(2.0 / L_avg) * (2.0 * lqs / inert_qs) * w_q2))
        for q_val in inert_qs[inert_qs <= n_req ** 0.25]:
            lqv = math.log(q_val)
            qm = q_val ** 4
            e_exp = 4
            while qm <= n_req:
                we = max(0.0, 1.0 - (e_exp * lqv / L_avg) / alpha)
                if we > 0.0:
                    higher_pow_1level += -(2.0 / L_avg) * (2.0 * lqv / math.sqrt(qm)) * we
                qm *= q_val * q_val
                e_exp += 2

    # Ramified p = 2 channel: psi_k(1+i) = (-1)^k
    ram2 = 0.0
    m_exp = 1
    while (2 ** m_exp) <= n_req:
        wm = max(0.0, 1.0 - (m_exp * math.log(2.0) / L_avg) / alpha)
        if wm > 0.0:
            if m_exp % 2 == 0:
                avg_s = 1.0
            else:
                avg_s = float(np.sum(wk_norm * ((-1.0) ** ks)))
            contrib = -(2.0 / L_avg) * (avg_s * math.log(2.0) / (2.0 ** (0.5 * m_exp))) * wm
            if m_exp <= 2:
                ram2 += contrib
            else:
                higher_pow_1level += contrib
        m_exp += 1

    c_split_off_diag_hann = split_p1_1level
    c_inert_and_pow_diag = inert_q2 + split_p2_1level + ram2 + higher_pow_1level
    total_1level = 1.0 + c_inert_and_pow_diag + c_split_off_diag_hann
    usp_target = (1.0 - 0.5 * alpha) if alpha <= 1.0 else (1.0 / (2.0 * alpha))
    m9_excess_target = 0.0 if alpha <= 1.0 else ((alpha - 1.0) ** 2) / (2.0 * alpha)

    # Exact 2nd moment / variance decomposition for S_split(k) = sum 2 c_wax cos(k phi_p)
    cs = np.cos(np.outer(ks, phi_sp))
    S_k = 2.0 * (cs @ c_wax)
    second_moment_wax = float(np.sum(wk_norm * (S_k ** 2)))
    var_wax = second_moment_wax - float(np.sum(wk_norm * S_k)) ** 2
    diag_base = float(np.sum(2.0 * (c_wax ** 2)))
    diag_osc = float(np.sum((c_wax ** 2) * _hann_avg_arr(K, 2.0 * phi_sp)))
    diag_total = diag_base + diag_osc
    offdiag_total = second_moment_wax - diag_total

    # Check Plucker concentration inside the Waxman 2nd-moment off-diagonal
    n_sp = len(ps_sp)
    plucker_offdiag_near_signed = 0.0
    plucker_offdiag_near_abs = 0.0
    plucker_offdiag_abs_total = 0.0
    plucker_offdiag_check_sum = 0.0
    k2 = np.int64(K * K)
    if n_sp >= 2:
        i_idx, j_idx = np.triu_indices(n_sp, 1)
        det = as_sp[i_idx] * bs_sp[j_idx] - as_sp[j_idx] * bs_sp[i_idx]
        near = k2 * (det * det) <= 4 * ps_sp.astype(np.int64)[i_idx] * ps_sp.astype(np.int64)[j_idx]
        cc_mat = ((cs.T * wk_norm[None, :]) @ cs)[i_idx, j_idx]
        pair_vals = 8.0 * c_wax[i_idx] * c_wax[j_idx] * cc_mat
        # Check exact identity: S_split(k) = sum 2 c_p cos(k phi_p) => E[(S_split)^2] - Diag = sum_{i<j} 8 c_i c_j E[cos(k phi_i) cos(k phi_j)]
        plucker_offdiag_check_sum = float(np.sum(pair_vals))
        assert abs(plucker_offdiag_check_sum - offdiag_total) <= 1e-11
        plucker_offdiag_abs_total = float(np.sum(np.abs(pair_vals)))
        plucker_offdiag_near_signed = float(np.sum(pair_vals[near]))
        plucker_offdiag_near_abs = float(np.sum(np.abs(pair_vals[near])))

    # Exact USp 1-level variance prediction for Fejer test f_hat(u) = max(0, 1 - |u|/alpha)
    if alpha <= 1.0:
        usp_var_pred = (alpha * alpha) / 6.0
    else:
        usp_var_pred = 2.0 * (
            (0.5 - 2.0 / (3.0 * alpha) + 0.25 / (alpha * alpha))
            + (alpha / 3.0) * ((1.0 - 1.0 / alpha) ** 3)
        )

    receipts.plucker_m9_pair_checks += 1
    return {
        "K": int(K),
        "alpha": float(alpha),
        "L_avg": float(L_avg),
        "alpha_thresh_R6_GUARD_KS2": float(alpha_thresh),
        "X_can_exp_alpha_L": float(X_can),
        "X_alpha_matched_theta": float(X_alpha),
        "n_req": int(n_req),
        "split_primes_count": int(n_sp),
        "C_splitOffDiagHann_1level": float(c_split_off_diag_hann),
        "C_inertAndPowDiag_1level": float(c_inert_and_pow_diag),
        "inert_q2_channel": float(inert_q2),
        "total_1level_density": float(total_1level),
        "uspOneLevelDensity_target": float(usp_target),
        "M9_split_excess_target": float(m9_excess_target),
        "M9_1level_residual": float(c_split_off_diag_hann - m9_excess_target),
        "waxman_second_moment": float(second_moment_wax),
        "waxman_variance": float(var_wax),
        "usp_variance_prediction": float(usp_var_pred),
        "waxman_diag_total": float(diag_total),
        "waxman_offdiag_total": float(offdiag_total),
        "waxman_offdiag_plucker_signed_share": (
            float(plucker_offdiag_near_signed / offdiag_total) if abs(offdiag_total) > 1e-15 else 0.0
        ),
        "waxman_offdiag_plucker_abs_share": (
            float(plucker_offdiag_near_abs / plucker_offdiag_abs_total)
            if plucker_offdiag_abs_total > 1e-15
            else 0.0
        ),
    }


# ---------------------------------------------------------------------------
# Section 2: Complex Non-Integer Gamorial Gamma(1+w) x FPSK x bandpass2D & #085
# ---------------------------------------------------------------------------


def run_gamorial_fpsk_bandpass_085_section(
    receipts: NativeOperatorReceipts,
) -> Dict[str, object]:
    """
    1) Verify `#085` exact crescent/ovoid geometry (`|1 - 1/s|^2 - 1 = (1 - 2 Re(s))/|s|^2`,
       right half-strip `|u| < 1 and |u - 1/2| > 1/2`, `kRootTowerGridLift`, `bangZeroCircleSwitch`),
    2) Evaluate 2D `FPSK` + `bandpass2D` observable at complex non-integer Gamorial anchors
       `w = 1/2 + i t_w` and `w = N + 1/2 + i t_w` against explicit predicted Poisson-dual
       asymptotic/envelope formulas,
    3) Stitch Even-Omega `Model-B r = -1` involution cleanly across `[-1, +1]`.
    """
    with mp.workdps(50):
        # 1) #085 Crescent / Ovoid Geometry
        crescent_samples = []
        for sigma in (0.25, 0.5, 0.75, 0.9, 1.0, 1.5):
            for t in (0.5, 2.0, 14.134725):
                s = mp.mpc(sigma, t)
                u = 1 - 1 / s
                w = (1 - s) / s
                assert abs(u + w) < mp.mpf("1e-46")
                lhs_disk = abs(u) ** 2 - 1
                rhs_disk = (1 - 2 * mp.re(s)) / (abs(s) ** 2)
                err_disk = float(abs(lhs_disk - rhs_disk))
                assert err_disk < 1e-45

                lhs_cresc = abs(u - mp.mpf("0.5")) ** 2 - mp.mpf("0.25")
                rhs_cresc = (1 - mp.re(s)) / (abs(s) ** 2)
                rhs_cresc_u = (1 - mp.re(s)) * (abs(1 - u) ** 2)
                err_cresc = float(max(abs(lhs_cresc - rhs_cresc), abs(lhs_cresc - rhs_cresc_u)))
                assert err_cresc < 1e-45

                in_right_half_strip = 0.5 < sigma < 1.0
                in_crescent_u = (abs(u) < 1) and (abs(u - mp.mpf("0.5")) > mp.mpf("0.5"))
                assert in_right_half_strip == in_crescent_u
                receipts.crescent_085_checks += 1
                if t == 14.134725:
                    crescent_samples.append(
                        {
                            "sigma": float(sigma),
                            "t": float(t),
                            "u_re": float(mp.re(u)),
                            "u_im": float(mp.im(u)),
                            "abs_u_sq_minus_1": float(lhs_disk),
                            "abs_u_minus_half_sq_minus_quarter": float(lhs_cresc),
                            "in_right_half_strip_crescent": bool(in_crescent_u),
                            "max_identity_err": max(err_disk, err_cresc),
                        }
                    )

        # kRootTowerGridLift (k=1) & bangZeroCircleSwitch
        for tw in (1, 3, 7):
            for rs in (0, 2, 5):
                z_grid = mp.mpc(tw, rs)
                h90 = mp.conj(z_grid) / z_grid
                s_inv = 1 / (1 + h90)
                expected = mp.mpf("0.5") + mp.j * (mp.mpf(rs) / (2 * tw))
                assert float(abs(s_inv - expected)) < 1e-46
                assert float(abs(abs(h90) - 1)) < 1e-46
                receipts.crescent_085_checks += 1

        # bangZeroCircleSwitch J_R(z) = -R^2 / z on d * u = n and fixed poles +- i R
        for d, u_cof in ((3, 17), (7, 29)):
            R = mp.sqrt(d * u_cof)
            j_d = -(R ** 2) / d
            j_neg_u = -(R ** 2) / (-u_cof)
            assert float(abs(j_d + u_cof)) < 1e-46
            assert float(abs(j_neg_u - d)) < 1e-46
            j_pole = -(R ** 2) / (mp.j * R)
            assert float(abs(j_pole - mp.j * R)) < 1e-46
            receipts.crescent_085_checks += 1

        # 2) Complex Non-Integer Gamorial A(w) = Gamma(1 + w) x FPSK x bandpass2D
        # Precompute bandpass2D values on [-L_box, L_box]^2 for pi=(2,1) (N=5, e=1) and pi=(3,2) (N=13, e=1)
        clk_0 = FPSKRowClock.from_divisor((1, 0), receipts)
        pi_5 = (2, 1)
        clk_5 = FPSKRowClock.from_divisor(pi_5, receipts)
        n_5 = gauss_norm(pi_5)

        l_box = 85
        bp5_points: List[Tuple[int, int, int, int]] = []
        for x in range(-l_box, l_box + 1):
            for y in range(-l_box, l_box + 1):
                r2 = x * x + y * y
                if r2 > l_box * l_box:
                    continue
                hb = bandpass_2d(n_5, clk_5, clk_0, x, y)
                if hb != 0:
                    bp5_points.append((x, y, r2, hb))
                    receipts.bandpass_2d_checks += 1

        # Dual surviving modes for pi_bar = (2, -1) (b_pulse_gauss((2,-1), (kx, ky)) == 0, non-(0,0))
        pi_5_bar = (2, -1)
        dual_r2_5: List[int] = []
        for kx in range(-24, 25):
            for ky in range(-24, 25):
                if kx == 0 and ky == 0:
                    continue
                if b_pulse_gauss(pi_5_bar, (kx, ky)) == 1:
                    continue
                dual_r2_5.append(kx * kx + ky * ky)

        gamorial_rows = []
        for N_int in (0, 1, 2, 3, 4):
            for t_w in (0.25, 0.5, 1.0, 2.0, 4.0):
                w = mp.mpc(N_int + 0.5, t_w)
                A_w = mp.gamma(1 + w)
                A_w1 = mp.gamma(2 + w)
                shift_err = float(abs(A_w1 - (1 + w) * A_w) / abs(A_w1))
                conj_err = float(abs(mp.gamma(1 + mp.conj(w)) - mp.conj(A_w)) / abs(A_w))
                assert shift_err < 1e-45 and conj_err < 1e-45

                # Offset transport check
                z_phys = mp.mpc(12.5, -3.25)
                u_off = z_phys - A_w
                u_next = u_off + A_w - A_w1
                assert float(abs((A_w1 + u_next) - z_phys)) < 1e-44
                assert float(abs(u_next - (u_off - w * A_w))) < 1e-44

                # Stirling asymptotic log-modulus envelope:
                # log|Gamma(1+w)| ~ (Re(w)+1/2) log|1+w| - (Re(w)+1) - Im(w)*arg(1+w) + 0.5*log(2*pi)
                z1 = 1 + w
                stirling_log = (
                    (mp.re(w) + mp.mpf("0.5")) * mp.log(abs(z1))
                    - (mp.re(w) + 1)
                    - mp.im(w) * mp.arg(z1)
                    + mp.mpf("0.5") * mp.log(2 * mp.pi)
                )
                stirling_ratio = float(abs(A_w) / mp.exp(stirling_log))

                # Observable 1: Modulus-anchored Gamorial X_env = pi * |Gamma(1+w)| (always Re > 0)
                X_env = mp.pi * abs(A_w)
                primal_env = mp.fsum(
                    hb * mp.exp(-mp.pi * r2 / X_env) for _, _, r2, hb in bp5_points
                )
                dual_env = X_env * mp.fsum(
                    mp.exp(-mp.pi * X_env * r2 / n_5) for r2 in dual_r2_5
                )
                # Explicit asymptotic envelope prediction:
                # For X_env / N_pi >= 1.5, shortest dual vectors |k*|=1 (x4) + |k*|^2=2 (x4) dominate;
                # For X_env / N_pi < 1.5, primal (0,0) = N_pi - 1 minus nearest lattice shell (r2=1,2) dominates.
                pred_dual_asym = X_env * (
                    4 * mp.exp(-mp.pi * X_env / n_5) + 4 * mp.exp(-2 * mp.pi * X_env / n_5)
                )
                pred_small_asym = (n_5 - 1) - 4 * mp.exp(-mp.pi / X_env)
                poisson_rel_err_env = float(abs(primal_env - dual_env) / max(mp.mpf("1e-30"), abs(dual_env)))
                # Note when X_env >= 1.0, finite l_box=85 matches dual_r2_5 down to ~1e-20 even at dual~1e-42!
                if float(X_env) >= 1.0:
                    assert poisson_rel_err_env < 1e-15, (
                        f"Poisson mismatch at N={N_int}, t_w={t_w}: {poisson_rel_err_env}"
                    )

                # Observable 2: Direct complex Gamorial scale X_cx = Gamma(1 + w) (valid iff Re(X_cx) > 0!)
                re_ax = float(mp.re(A_w))
                cx_sector_valid = re_ax > 0.15 * float(abs(A_w))
                cx_poisson_rel_err = None
                cx_asym_rel_err = None
                cx_primal_val = None
                cx_dual_val = None
                if cx_sector_valid and 0.6 <= float(abs(A_w)) <= 20.0:
                    primal_cx = mp.fsum(
                        hb * mp.exp(-mp.pi * r2 / A_w) for _, _, r2, hb in bp5_points
                    )
                    dual_cx = A_w * mp.fsum(
                        mp.exp(-mp.pi * A_w * r2 / n_5) for r2 in dual_r2_5
                    )
                    pred_cx = A_w * (
                        4 * mp.exp(-mp.pi * A_w / n_5) + 4 * mp.exp(-2 * mp.pi * A_w / n_5)
                    )
                    cx_poisson_rel_err = float(abs(primal_cx - dual_cx) / max(mp.mpf("1e-20"), abs(dual_cx)))
                    cx_asym_rel_err = float(abs(dual_cx - pred_cx) / max(mp.mpf("1e-20"), abs(dual_cx)))
                    assert cx_poisson_rel_err < 1e-7
                    cx_primal_val = [float(mp.re(primal_cx)), float(mp.im(primal_cx))]
                    cx_dual_val = [float(mp.re(dual_cx)), float(mp.im(dual_cx))]

                receipts.gamorial_model_b_checks += 1
                gamorial_rows.append(
                    {
                        "N": int(N_int),
                        "t_w": float(t_w),
                        "abs_Gamma_1_plus_w": float(abs(A_w)),
                        "arg_Gamma_1_plus_w": float(mp.arg(A_w)),
                        "stirling_abs_ratio": float(stirling_ratio),
                        "X_env": float(X_env),
                        "primal_bandpass2D_env": float(primal_env),
                        "dual_bandpass2D_env": float(dual_env),
                        "pred_dual_asym_env": float(pred_dual_asym),
                        "pred_small_asym_env": float(pred_small_asym),
                        "poisson_rel_err_env": float(poisson_rel_err_env),
                        "complex_Re_pos_sector": bool(cx_sector_valid),
                        "cx_primal": cx_primal_val,
                        "cx_dual": cx_dual_val,
                        "cx_poisson_rel_err": cx_poisson_rel_err,
                        "cx_asym_rel_err": cx_asym_rel_err,
                    }
                )

    # 3) Stitch Even-Omega Model-B r in [-1, +1] across primary Q_1 (N(alpha) <= 2,500)
    u_q1 = 2500
    rad_q1 = math.isqrt(u_q1)
    q1_primaries: List[Int2] = []
    for a in range(1, rad_q1 + 1):
        for b in range(0, math.isqrt(u_q1 - a * a) + 1):
            q1_primaries.append((a, b))
    q1_primaries.sort(key=lambda z: (gauss_norm(z), z[0], z[1]))

    q1_primes: List[Int2] = []
    q1_small: List[Int2] = []
    sqrt_q1 = math.isqrt(u_q1)
    q1_even_omega: List[Tuple[Int2, int, bool]] = []  # (alpha, norm, is_PB_sqfree)

    for alpha in q1_primaries:
        na = gauss_norm(alpha)
        if na == 1:
            continue
        rem = alpha
        exps: List[int] = []
        for pi in q1_small:
            if gauss_norm(pi) ** 2 > gauss_norm(rem):
                break
            receipts.b_pulse_gauss_calls += 1
            if b_pulse_gauss(pi, rem) == 1:
                e = 0
                while b_pulse_gauss(pi, rem) == 1:
                    e += 1
                    n_pi = gauss_norm(pi)
                    pr = gauss_mul(rem, gauss_conj(pi))
                    q_div = (pr[0] // n_pi, pr[1] // n_pi)
                    qa, qb = q_div
                    if qa > 0 and qb >= 0:
                        rem = (qa, qb)
                    elif qa <= 0 and qb > 0:
                        rem = (qb, -qa)
                    elif qa < 0 and qb <= 0:
                        rem = (-qa, -qb)
                    else:
                        rem = (-qb, qa)
                exps.append(e)
        if rem != (1, 0):
            exps.append(1)
            if len(exps) == 1 and exps[0] == 1:
                q1_primes.append(alpha)
                if na <= sqrt_q1:
                    q1_small.append(alpha)
        big_om = sum(exps)
        if big_om % 2 == 0 and big_om >= 2:
            is_pb = all(e == 1 for e in exps)  # PS_PB (B = ell = 0) vs PS_SQ + MixedEven (B + ell >= 1)
            q1_even_omega.append((alpha, na, is_pb))

    model_b_stitch_rows = []
    for w_label, w_c in (
        ("w=1/2+0.5i", complex(0.5, 0.5)),
        ("w=2.5+0.5i", complex(2.5, 0.5)),
        ("w=3.5+1.0i", complex(3.5, 1.0)),
    ):
        with mp.workdps(30):
            x_scale = float(mp.pi * abs(mp.gamma(1 + mp.mpc(w_c.real, w_c.imag))))
        s_eval = complex(1.25, 0.5)
        k_hecke = 1
        pb_sum = 0j
        sqmix_sum = 0j
        for (a, b), na, is_pb in q1_even_omega:
            zc = complex(a, b)
            psi_k = (zc ** (4 * k_hecke)) / (float(na) ** (2 * k_hecke))
            term = psi_k * (float(na) ** (-s_eval)) * math.exp(-float(na) / x_scale)
            if is_pb:
                pb_sum += term
            else:
                sqmix_sum += term

        r_sweep = {}
        for r_param in (-1.0, -0.5, 0.0, 0.5, 1.0):
            val = pb_sum + r_param * sqmix_sum
            r_sweep[str(r_param)] = [float(val.real), float(val.imag)]
        err_neg1_iso = abs((pb_sum + 1.0 * sqmix_sum) + (pb_sum - 1.0 * sqmix_sum) - 2.0 * pb_sum)
        err_neg1_diff = abs((pb_sum + 1.0 * sqmix_sum) - (pb_sum - 1.0 * sqmix_sum) - 2.0 * sqmix_sum)
        assert err_neg1_iso < 1e-13 and err_neg1_diff < 1e-13
        receipts.gamorial_model_b_checks += 1
        model_b_stitch_rows.append(
            {
                "anchor_label": w_label,
                "X_scale": float(x_scale),
                "even_omega_count": len(q1_even_omega),
                "pb_count": sum(1 for _, _, flag in q1_even_omega if flag),
                "sq_mixed_count": sum(1 for _, _, flag in q1_even_omega if not flag),
                "S_EvenPB": [float(pb_sum.real), float(pb_sum.imag)],
                "S_SqMixed": [float(sqmix_sum.real), float(sqmix_sum.imag)],
                "r_sweep_re_im": r_sweep,
                "err_modelB_neg1_isolation": float(err_neg1_iso),
                "err_modelB_neg1_difference": float(err_neg1_diff),
            }
        )

    return {
        "crescent_085_samples": crescent_samples,
        "gamorial_bandpass2d_rows": gamorial_rows,
        "model_b_r_neg1_to_pos1_stitch": model_b_stitch_rows,
    }


# ---------------------------------------------------------------------------
# Section 3: Silo-A x Silo-B C1 / C2 Conditioning Stress Tests
# ---------------------------------------------------------------------------


def _build_coscaled_1d_toeplitz(M: int, w: float, b_phi: float = 1.0) -> np.ndarray:
    """Exact `CoScaledGramConditioningAndSignedHorizonEngine.coscaledToeplitzCoeffs` matrix."""
    c0 = w * b_phi * (4.0 * (math.cosh(0.5 * w) ** 2) + 2.0)
    c1 = -4.0 * w * b_phi * math.cosh(0.5 * w)
    c2 = w * b_phi
    G = np.zeros((M, M), dtype=np.float64)
    idx = np.arange(M)
    G[idx, idx] = c0
    if M > 1:
        G[idx[:-1], idx[1:]] = c1
        G[idx[1:], idx[:-1]] = c1
    if M > 2:
        G[idx[:-2], idx[2:]] = c2
        G[idx[2:], idx[:-2]] = c2
    return G


def _squier_H3_and_inv(u: int, v: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """
    Exact `SquierComplexLDLAndFiveUPClockHardeningBridge` 3x3 Hermitian metric:
      H_3(s) = L_3(s) D_3(2 Re s) L_3(s)^H,   H_3(s)^{-1} = L_3(s)^{-H} D_3(2 Re s)^{-1} L_3(s)^{-1}.
    """
    denom = float(u * u + v * v)
    s = complex(float(u * u - v * v) / denom, float(2 * u * v) / denom)
    sb = 1.0 / s
    a = 2.0 * s.real  # = 2*(u^2 - v^2)/(u^2 + v^2)
    H = np.array(
        [
            [a, -sb, 0.0],
            [-s, a, -sb],
            [0.0, -s, a],
        ],
        dtype=np.complex128,
    )
    d1 = a
    d2 = (a * a - 1.0) / a
    d3 = a * (a * a - 2.0) / (a * a - 1.0)
    assert d1 > 0.0 and d2 > 0.0 and d3 > 0.0
    D = np.diag([d1, d2, d3]).astype(np.complex128)
    D_inv = np.diag([1.0 / d1, 1.0 / d2, 1.0 / d3]).astype(np.complex128)
    L = np.array(
        [
            [1.0, 0.0, 0.0],
            [-s / d1, 1.0, 0.0],
            [0.0, -s / d2, 1.0],
        ],
        dtype=np.complex128,
    )
    L_inv = np.linalg.inv(L)
    H_inv = L_inv.conj().T @ D_inv @ L_inv
    assert np.linalg.norm(H - L @ D @ L.conj().T) < 1e-12
    assert np.linalg.norm(H @ H_inv - np.eye(3)) < 1e-12
    return H, H_inv, L, D, L_inv


def _burau_3x3(j: int, t_val: complex) -> np.ndarray:
    M = np.eye(3, dtype=np.complex128)
    M[j, j] = -t_val
    if j - 1 >= 0:
        M[j - 1, j] = 1.0
    if j + 1 < 3:
        M[j + 1, j] = t_val
    return M


def _chi4(n: int) -> int:
    r = n & 3
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def run_silo_ab_conditioning_stress_tests(
    p_all: np.ndarray,
    a_all: np.ndarray,
    b_all: np.ndarray,
    receipts: NativeOperatorReceipts,
) -> Dict[str, object]:
    """
    C1 (`R10-GRH1`) vs RH-GUARD-42 (`576 x^2` Toeplitz wall) &
    C2 (`R10-GRH2`) Model-B r=-1 + Gamorial moment scaling vs RH-GUARD-43.
    """
    # --- C1: RH-GUARD-42 1D Toeplitz Wall vs 2D bandpass2D + Squier LDL^H + L(s, chi_-4)/L(s, psi_k) ---
    guard42_1d_rows = []
    for x_val in (4.0, 16.0, 64.0, 256.0):
        w = 1.0 / math.sqrt(x_val)
        for M in (16, 32, 64, 128):
            if w * M < 8.0:
                continue
            G1 = _build_coscaled_1d_toeplitz(M, w, 1.0)
            eigs = np.linalg.eigvalsh(G1)
            lmin = float(eigs[0])
            lmax = float(eigs[-1])
            cond = lmax / lmin
            assert lmin > 0.0
            assert (2.0 * x_val * x_val / 81.0) * 0.999 <= cond <= (576.0 * x_val * x_val) * 1.001
            receipts.silo_ab_conditioning_checks += 1
            guard42_1d_rows.append(
                {
                    "x": float(x_val),
                    "w": float(w),
                    "M": int(M),
                    "lambda_min": float(lmin),
                    "lambda_max": float(lmax),
                    "cond": float(cond),
                    "wall_576_x2": float(576.0 * x_val * x_val),
                    "lower_2x2_over_81": float(2.0 * x_val * x_val / 81.0),
                }
            )

    # Squier cone primes (a^4 + b^4 > 6 a^2 b^2) for closedPrimeChainC & Squier-coupled 2D Gram
    cone_mask = (a_all ** 4 + b_all ** 4) > (6 * (a_all ** 2) * (b_all ** 2))
    cone_a = a_all[cone_mask]
    cone_b = b_all[cone_mask]
    cone_p = p_all[cone_mask]
    assert int(cone_p[0]) == 17 and int(cone_a[0]) == 4 and int(cone_b[0]) == 1

    # Squier H_3(s_1)^{-1} for (4,1) and closedPrimeChainC across M in {8, 16, 32, 64, 128}
    _, H1_inv, _, _, _ = _squier_H3_and_inv(4, 1)
    h1_eigs = np.linalg.eigvalsh(H1_inv)
    cond_h1_inv = float(h1_eigs[-1] / h1_eigs[0])

    squier_chain_rows = []
    # 2D bandpass2D + L(s, psi_k) & L(s, chi_-4) Hermitian Gram matrices across M in {8, 16, 32, 64, 128}
    # Carrier: split primes p <= 5000 (332 primes) weighted by bandpass2D-compatible smooth weight
    # w_p = exp(-p / 2500) * (log p / sqrt(p)) and chi_{-4}(p) = +1 on split primes!
    m_car = p_all <= 5000
    p_car = p_all[m_car].astype(np.float64)
    th_car = np.arctan2(b_all[m_car].astype(np.float64), a_all[m_car].astype(np.float64))
    w_car = (np.log(p_car) / np.sqrt(p_car)) * np.exp(-p_car / 2500.0)
    # Include bandpass2D(N_5=5) indicator on primary split-prime coordinates (a, b) for pi=(2,1)
    clk_0 = FPSKRowClock.from_divisor((1, 0), receipts)
    clk_5 = FPSKRowClock.from_divisor((2, 1), receipts)
    bp_car = np.array(
        [1.0 + 0.1 * bandpass_2d(5, clk_5, clk_0, int(aa), int(bb)) for aa, bb in zip(a_all[m_car], b_all[m_car])],
        dtype=np.float64,
    )
    # Verify chi_{-4} on all odd primes <= 5000
    assert all(_chi4(int(pp)) == 1 for pp in p_all[m_car])
    w_eff = w_car * bp_car
    u_car = np.log(p_car) / math.log(5000.0)

    # Also build 2D bandpass2D + chi_-4 grid Gram at dynamic bandwidth w = 1/sqrt(x)
    x_stress = 64.0
    w_stress = 1.0 / math.sqrt(x_stress)

    for M in (8, 16, 32, 64, 128):
        # (a) Closed Squier prime-loop unitary chain W_M
        u0, v0 = int(cone_a[0]), int(cone_b[0])
        _, H_end_inv, L_end, D_end, L_end_inv = _squier_H3_and_inv(u0, v0)
        W_M = np.eye(3, dtype=np.complex128)
        for idx in range(M):
            u_c, v_c = int(cone_a[idx]), int(cone_b[idx])
            u_n, v_n = (int(cone_a[idx + 1]), int(cone_b[idx + 1])) if idx + 1 < M else (u0, v0)
            _, _, L_c, D_c, L_c_inv = _squier_H3_and_inv(u_c, v_c)
            _, _, L_n, D_n, _ = _squier_H3_and_inv(u_n, v_n)
            S_cn = np.diag(np.sqrt(np.real(np.diag(D_n)) / np.real(np.diag(D_c)))).astype(np.complex128)
            T_cn = L_n @ S_cn @ L_c_inv
            denom_c = float(u_c * u_c + v_c * v_c)
            s_c = complex(float(u_c * u_c - v_c * v_c) / denom_c, float(2 * u_c * v_c) / denom_c)
            B_c = _burau_3x3(idx % 3, s_c * s_c)
            W_M = (T_cn @ B_c) @ W_M
        unitary_err = float(np.linalg.norm(W_M.conj().T @ H_end_inv @ W_M - H_end_inv))
        eig_lock_err = float(np.max(np.abs(np.abs(np.linalg.eigvals(W_M)) - 1.0)))
        assert unitary_err < 1e-10 and eig_lock_err < 1e-10

        # (b) Kronecker Squier H_3^{-1} x G_1D(M, w=1/sqrt(64))
        G1_stress = _build_coscaled_1d_toeplitz(M, w_stress, 1.0)
        G_kron = np.kron(H1_inv, G1_stress)
        eigs_kron = np.linalg.eigvalsh(G_kron)
        eigs_g1 = np.linalg.eigvalsh(G1_stress)
        cond_kron = float(eigs_kron[-1] / eigs_kron[0])
        cond_g1 = float(eigs_g1[-1] / eigs_g1[0])
        assert abs(cond_kron - cond_h1_inv * cond_g1) / cond_kron < 1e-8

        # (c) 2D bandpass2D + Hecke FPSK Gram G_FPSK(M):
        #     (c1) half-arc (a > b only, phi in (0, pi)) -> Szego-arc exponential collapse at large M
        #     (c2) full Q1 conjugate-paired (a, b) & (b, a), phi in (0, 2*pi) -> O(1) well-conditioned!
        js = np.arange(1, M + 1, dtype=np.float64)
        V_fpsk_half = np.exp(-1j * 4.0 * np.outer(js, th_car))
        G_fpsk_half = (V_fpsk_half * w_eff[None, :]) @ V_fpsk_half.conj().T
        eigs_fpsk_half = np.linalg.eigvalsh(G_fpsk_half)
        lmin_fpsk_half = float(eigs_fpsk_half[0])
        cond_fpsk_half = float(eigs_fpsk_half[-1] / max(1e-16, abs(lmin_fpsk_half)))

        th_q1 = np.concatenate([th_car, 0.5 * math.pi - th_car])
        w_q1 = np.concatenate([w_eff, w_eff])
        V_fpsk_q1 = np.exp(-1j * 4.0 * np.outer(js, th_q1))
        G_fpsk_q1 = (V_fpsk_q1 * w_q1[None, :]) @ V_fpsk_q1.conj().T
        eigs_fpsk_q1 = np.linalg.eigvalsh(G_fpsk_q1)
        lmin_fpsk_q1 = float(eigs_fpsk_q1[0])
        cond_fpsk_q1 = float(eigs_fpsk_q1[-1] / lmin_fpsk_q1)
        assert lmin_fpsk_q1 > 0.0

        # (d) 2D bandpass2D + chi_{-4} power-moment Hankel Gram G_Hankel(M): G_{jk} = sum_p w_eff(p) u_p^{j+k}
        powers = np.arange(0, M, dtype=np.float64)
        V_hank = u_car[None, :] ** powers[:, None]
        G_hankel = (V_hank * w_eff[None, :]) @ V_hank.T
        eigs_hank = np.linalg.eigvalsh(G_hankel)
        lmin_hank = float(eigs_hank[0])
        cond_hank = float(eigs_hank[-1] / max(1e-300, abs(lmin_hank)))

        receipts.silo_ab_conditioning_checks += 1
        squier_chain_rows.append(
            {
                "M": int(M),
                "squier_W_M_metric_err": float(unitary_err),
                "squier_W_M_unit_circle_eig_err": float(eig_lock_err),
                "squier_H1_inv_cond": float(cond_h1_inv),
                "squier_kron_G1D_x64_lmin": float(eigs_kron[0]),
                "squier_kron_G1D_x64_cond": float(cond_kron),
                "G1D_x64_cond": float(cond_g1),
                "bandpass2D_FPSK_half_arc_lmin": float(lmin_fpsk_half),
                "bandpass2D_FPSK_half_arc_cond": float(cond_fpsk_half),
                "bandpass2D_FPSK_full_Q1_lmin": float(lmin_fpsk_q1),
                "bandpass2D_FPSK_full_Q1_cond": float(cond_fpsk_q1),
                "bandpass2D_Hankel_lmin": float(lmin_hank),
                "bandpass2D_Hankel_cond": float(cond_hank),
            }
        )

    # --- C2: RH-GUARD-43 vs Model-B r = -1 + Gamorial Gamma(1+w) Moment Scaling ---
    # 1) First-zero Chasse degree ceilings
    chasse_ceilings = {}
    for label, T1 in (("chi_plus12", 3.81), ("chi_minus4", 6.0209), ("xi", 14.134725)):
        ceil_val = ((T1 * T1 + 0.25) ** 2) / (T1 * T1)
        chasse_ceilings[label] = {"T_1": float(T1), "chasse_d_max_bound": float(ceil_val)}
    assert chasse_ceilings["chi_plus12"]["chasse_d_max_bound"] < 16.0
    assert chasse_ceilings["chi_minus4"]["chasse_d_max_bound"] < 37.0
    assert chasse_ceilings["xi"]["chasse_d_max_bound"] >= 200.0

    # 2) Compute exact chi_{-4} Polya kernel moments gamma_k(r) under Model-B r in {+1, 0, -1}
    #    On K_{-4}(u) = 2 e^{3u/2} realParityTheta(4, chi4, .odd1, e^{2u}),
    #    where odd squarefree primes carry weight +1 and squarefull n carry weight r in [-1, +1].
    #    Evaluate gamma_k(r) = (k! / (2k)!) int_0^inf u^{2k} K_{-4}^{(r)}(u) du via high-acc quadrature.
    n_terms_theta = 40
    # Classify squarefree vs squarefull odd n < 2*n_terms_theta using b_pulse_z
    small_p_odd = [p for p in owners_through_pulse(10, receipts) if p >= 3]
    odd_ns = [2 * m + 1 for m in range(n_terms_theta)]
    is_sqf_n: Dict[int, bool] = {}
    for n_v in odd_ns:
        sqf = True
        for p_v in small_p_odd:
            if p_v * p_v > n_v:
                break
            if b_pulse_z(p_v * p_v, n_v) == 1:
                sqf = False
                break
        is_sqf_n[n_v] = sqf

    with mp.workdps(45):
        u_nodes = [mp.mpf(i) * mp.mpf("0.015") for i in range(1, 220)]
        du = mp.mpf("0.015")

        def polya_chi4_kernel(u_val, r_model_b: float):
            t_val = mp.exp(2 * u_val)
            acc = mp.mpf(0)
            for n_v in odd_ns:
                c_n = _chi4(n_v)
                if c_n == 0:
                    continue
                w_mb = mp.mpf(1) if is_sqf_n[n_v] else mp.mpf(r_model_b)
                acc += w_mb * c_n * n_v * mp.exp(-mp.pi * (n_v * n_v) * t_val / 4)
            return 4 * mp.exp(mp.mpf("1.5") * u_val) * acc

        model_b_c2_rows = []
        # Also evaluate a 2D Q1 primary smooth moment sequence (linear in N(alpha), where Model-B r
        # shifts gamma_k by O(1)) alongside K_{-4}(u) (where n=9 is damped by exp(-81*pi*e^{2u}/4))
        q1_sqf_norms = [p for p in p_all if p <= 200]
        q1_sqfull_norms = [p * p for p in q1_sqf_norms if p * p <= 200]
        for r_mb in (1.0, 0.0, -1.0):
            # Moment ratio mu_n = (int u^{2n+1} K(u) du) / (int u^{2n} K(u) du) at n = 15, 20, 30
            mu_by_n = {}
            kim_rad_by_n = {}
            for n_idx in (15, 20, 30):
                num = mp.fsum(
                    (u_v ** (2 * n_idx + 1)) * polya_chi4_kernel(u_v, r_mb) for u_v in u_nodes
                ) * du
                den = mp.fsum(
                    (u_v ** (2 * n_idx)) * polya_chi4_kernel(u_v, r_mb) for u_v in u_nodes
                ) * du
                mu_val = float(num / den)
                mu_by_n[str(n_idx)] = mu_val
                kim_rad_by_n[str(n_idx)] = float(n_idx * (n_idx - 1) / (4.0 * mu_val * mu_val))
            # 2D Q1 linear-norm Model-B moment ratio mu_n^{(2D)}(r) at scale X = 25
            mu_2d_by_n = {}
            for n_idx in (2, 4, 6):
                def _mom2d(p_pow: int) -> float:
                    s_sqf = sum((math.log(nn) ** p_pow) * math.exp(-nn / 25.0) for nn in q1_sqf_norms)
                    s_sqf_l = sum((math.log(nn) ** p_pow) * math.exp(-nn / 25.0) for nn in q1_sqfull_norms)
                    return s_sqf + r_mb * s_sqf_l
                mu_2d_by_n[str(n_idx)] = _mom2d(2 * n_idx + 1) / _mom2d(2 * n_idx)
            # Gamorial Gamma(1+w) scaling at w = 1/2 + i*0.5 and w = 3.5 + i*0.5
            gam_scaled = {}
            for w_lbl, w_mp in (("w=0.5+0.5i", mp.mpc("0.5", "0.5")), ("w=3.5+0.5i", mp.mpc("3.5", "0.5"))):
                # Scaled moment ratio |gamma_{n+1} / gamma_n| * |Gamma(1+w+n) / Gamma(2+w+n)|
                g0 = mp.fsum(polya_chi4_kernel(u_v, r_mb) for u_v in u_nodes) * du
                g15 = mp.fsum((u_v ** 30) * polya_chi4_kernel(u_v, r_mb) for u_v in u_nodes) * du
                gam_scaled[w_lbl] = float(
                    abs((g15 / g0) / mp.gamma(1 + w_mp + 15))
                )
            receipts.silo_ab_conditioning_checks += 1
            model_b_c2_rows.append(
                {
                    "model_B_r": float(r_mb),
                    "mu_n": mu_by_n,
                    "kimLeeRadius_n": kim_rad_by_n,
                    "mu_n_2d_linear_norm_X25": mu_2d_by_n,
                    "gamorial_scaled_tail_15": gam_scaled,
                }
            )

    # 3) Fixed-R vs Gamorial R(w) Annular Margin Collapse (RH-GUARD-43 Part 2)
    r0_floor = 0.25
    annular_rows = []
    for R_label, R_val in (("fixed_H_220", 220.0), ("gamorial_N4_t0.5", 11.11), ("gamorial_N6_t0.5", 243.5)):
        # Exact collapse boundary: S_crit = R * exp(-r0 / 2)
        S_crit = R_val * math.exp(-0.5 * r0_floor)
        sweep_S = []
        for frac in (0.50, 0.70, 0.85, 0.90, 0.95, 0.99):
            S_val = frac * R_val
            pair_budget = 2.0 * math.log(R_val / S_val)
            net_margin = pair_budget - r0_floor
            assert (net_margin < 0.0) == (R_val < S_val * math.exp(0.5 * r0_floor))
            sweep_S.append(
                {
                    "S_over_R": float(frac),
                    "S": float(S_val),
                    "two_log_R_over_S": float(pair_budget),
                    "net_annular_margin": float(net_margin),
                    "collapsed": bool(net_margin < 0.0),
                }
            )
        receipts.silo_ab_conditioning_checks += 1
        annular_rows.append(
            {
                "R_label": R_label,
                "R": float(R_val),
                "r0_floor": float(r0_floor),
                "S_crit_collapse": float(S_crit),
                "S_sweep": sweep_S,
            }
        )

    return {
        "C1_RH_GUARD_42_1D_toeplitz_baseline": guard42_1d_rows,
        "C1_silo_AB_Squier_FPSK_Hankel_stress": squier_chain_rows,
        "C2_RH_GUARD_43_chasse_firstZero_ceilings": chasse_ceilings,
        "C2_model_B_r_and_gamorial_moments_chi4": model_b_c2_rows,
        "C2_annular_margin_collapse_RH_GUARD_43": annular_rows,
    }


def main() -> None:
    t0 = time.perf_counter()
    receipts = NativeOperatorReceipts()

    # 1. Build live #013 WaveRasterCarrier (A=720) & uncapped split-prime lattice up to 350,000
    t_car0 = time.perf_counter()
    carrier = WaveRasterCarrier(ANCHOR_FACT_6, P_MAX_UNCAPPED, receipts)
    p_all, a_all, b_all, odd_ps = build_split_prime_lattice(carrier, P_MAX_UNCAPPED, receipts)
    t_car1 = time.perf_counter()

    # 2. Section 1A & 1B: Uncapped Plucker concentration + I x I / C x C dyadic decomposition
    t_s10 = time.perf_counter()
    plucker_grid = []
    # Match Astra review.py exactly on K=30, alpha=1.30 and sweep K in {20, 30, 50, 80}
    alphas_by_k = {
        20: (0.6, 0.8, 1.0, 1.15, 1.30, 1.45),
        30: (0.6, 0.8, 1.0, 1.15, 1.30, 1.45),
        50: (0.6, 0.8, 1.0, 1.15, 1.30, 1.45),
        80: (0.6, 0.8, 1.0, 1.15, 1.30, 1.45),
    }
    for K, a_list in alphas_by_k.items():
        for alpha in a_list:
            do_dyadic = (K == 30 and alpha in (1.0, 1.30, 1.45)) or (K == 80 and alpha in (1.0, 1.30))
            row = analyze_plucker_and_sectors_for_k_alpha(
                K, alpha, p_all, a_all, b_all, do_dyadic, receipts
            )
            if K == 30 and alpha == 1.30:
                # Cross-check against Astra review.json exact numbers
                assert row["cutoff"] == 6926
                assert row["total_pairs"] == 95703
                assert row["near_pairs_plucker"] == 15775
                assert abs(row["signed_share"] - 1.01054) < 1e-3
                assert abs(row["abs_share"] - 0.92392) < 1e-3
            plucker_grid.append(row)

    # 3. Section 1C: Exact M9 1-level density channel C.splitOffDiagHann(K, alpha) vs Waxman 2nd-moment
    m9_bridge_rows = []
    for K in (20, 30, 50, 80, 150):
        for alpha in (0.6, 0.8, 1.0, 1.15, 1.30, 1.45):
            m9_bridge_rows.append(
                analyze_m9_one_level_bridge(K, alpha, p_all, a_all, b_all, odd_ps, receipts)
            )
    t_s11 = time.perf_counter()

    # 4. Section 2: Complex non-integer Gamorial x FPSK x bandpass2D + #085 + Model-B r=-1
    t_s20 = time.perf_counter()
    sec2_res = run_gamorial_fpsk_bandpass_085_section(receipts)
    t_s21 = time.perf_counter()

    # 5. Section 3: Silo-A x Silo-B C1 / C2 Conditioning Stress Tests
    t_s30 = time.perf_counter()
    sec3_res = run_silo_ab_conditioning_stress_tests(p_all, a_all, b_all, receipts)
    t_s31 = time.perf_counter()

    elapsed_total = time.perf_counter() - t0
    assert elapsed_total < 180.0, f"Exceeded 180s budget: {elapsed_total:.2f}s"

    # Build deterministic byte-identical "results" payload (zero timestamps/timings inside!)
    results_payload = {
        "carrier_summary": {
            "anchor_A": int(ANCHOR_FACT_6),
            "p_max_uncapped": int(P_MAX_UNCAPPED),
            "odd_primes_count": int(len(odd_ps)),
            "split_1mod4_primes_count": int(len(p_all)),
            "wave0_odd_slots": int(len(carrier.wave0_odd_slots)),
            "wave0_coprime_slots": int(len(carrier.wave0_coprime_slots)),
        },
        "section1_plucker_uncapped_and_sectors": plucker_grid,
        "section1_m9_one_level_vs_quadratic_bridge": m9_bridge_rows,
        "section2_gamorial_fpsk_bandpass2d_085": sec2_res,
        "section3_silo_ab_c1_c2_conditioning": sec3_res,
        "guardrails": {
            "R10-GUARD-KS1": (
                "ACTIVE — Integer Plucker concentration (92%-101% signed/abs share of pair kernel "
                "K^2 det^2 <= 4 p q) governs the quadratic 2nd-moment off-diagonal diagonalization "
                "|phi_i - phi_j| <= 8/K across ALL alpha > 0, and is structurally decoupled from "
                "M9's linear 1-level density channel C.splitOffDiagHann(K, alpha) -> (alpha - 1)^2/(2*alpha) "
                "at alpha > 1 (which turns positive only past R6-GUARD-KS2's finite-K Poisson threshold "
                "alpha_thresh = 2 log(2K/pi)/L_avg > 1 and remains negative/small at moderate K <= 150)."
            ),
            "R10-GUARD-RH1": (
                "ACTIVE — Coupling Squier LDL^H H_3(s)^{-1} (O(1) metric conditioning, |lambda|=1 "
                "unit-circle lock) or 2D bandpass2D weights onto dynamic-bandwidth w = 1/sqrt(x) "
                "Toeplitz kernels (H_3^{-1} kron G_1D) or Hankel moment bases preserves or multiplies "
                "the RH-GUARD-42 576*x^2 / exponential conditioning wall; only fixed-basis orthogonal "
                "2D FPSK character Gram matrices remain O(1)-conditioned when carrier P_max >> M^2."
            ),
            "R10-GUARD-RH2": (
                "ACTIVE — Model-B r = -1 squarefree isolation + Gamorial Gamma(1+w) scaling cleanly "
                "modifies moment ratios and strips squarefull Euler weights, but does NOT bypass "
                "RH-GUARD-43's first-zero Dirichlet Chasse ceilings (chi_{+12} < 16, chi_{-4} < 37) "
                "or fixed-R annular pair-margin collapse 2 log(R/S) < r_0 as S -> R^-."
            ),
        },
    }

    results_sha256 = hashlib.sha256(
        json.dumps(results_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    receipt = {
        "run_id": "Run10-FPSK-12PSK-Goldbach-Band2-Lab-W4",
        "worker": "W4",
        "elapsed_seconds": round(elapsed_total, 4),
        "timings_seconds": {
            "wave_raster_and_split_lattice": round(t_car1 - t_car0, 4),
            "section1_plucker_and_m9": round(t_s11 - t_s10, 4),
            "section2_gamorial_085_model_b": round(t_s21 - t_s20, 4),
            "section3_silo_ab_conditioning": round(t_s31 - t_s30, 4),
        },
        "results_sha256": results_sha256,
        "native_operator_receipts": receipts.to_dict(),
        "all_checks_ok": True,
        "results": results_payload,
    }

    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"[W4 PASS] elapsed={elapsed_total:.2f}s | results_sha256={results_sha256[:16]}... "
        f"| checks={sum(receipt['native_operator_receipts'].values())}"
    )


if __name__ == "__main__":
    main()
