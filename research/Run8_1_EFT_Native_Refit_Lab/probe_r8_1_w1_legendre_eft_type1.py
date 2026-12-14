#!/usr/bin/env python3
"""
Run 8.1 Worker 1 (`R8.1-W1`):
EFT-Native Legendre `T_{z4}` Disjoint `#067`/`#068` LPF/GPF Partition,
`#043` `ExactFlicker` Dual-Form Equality + 7-Quota Conservation,
`#028` `Model-B r = -1` Squarefree Isolation,
and `#125` `wOrthZ` (`denom = q`) + Direct Type-I Linear Summation on `Q_hi`.

Strictly obeys `NFF-LAW-1` through `NFF-LAW-2c`:
- Pure integer-division pulses `b_pulse(q, x) = x // q - (x - 1) // q` and `#020` `tdm_endpoint_pulse`
- Live Wave-0 -> Wave-t clipped RASTER on `(A = 720, W = 30)`
- Live `#013` `(t_wave, r_slot, u_cof, rem)` carriers verified across all composite hits and `T_{z4}` elements
- Zero flat lookup tables, zero Euclidean divisor loops, zero 3-arg modular power calls,
  zero slice-step sieving, zero symbolic number-theory shortcuts, and strictly `denom = q`
  inside `#125` `parsevalE2Q` (never shifted prime-minus-one expectations).
"""

from __future__ import annotations

import ast
import json
import math
import re
import time
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

import numpy as np


# ---------------------------------------------------------------------------
# Native Operator Receipts Tracker (`> 0` required on every field)
# ---------------------------------------------------------------------------


@dataclass
class NativeOperatorReceipts:
    disjoint_lpf_gpf_owner_checks: int = 0
    exact_flicker_rep1_eq_rep2_checks: int = 0
    modelB_neg1_checks: int = 0
    worthz_type1_checks: int = 0
    wave_shear_live_carrier_checks: int = 0
    b_pulse_and_tdm_checks: int = 0
    exact_species14_checks: int = 0
    exact_flicker_7quota_cert_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        return asdict(self)


# ---------------------------------------------------------------------------
# `#016` b_pulse, `#020` tdmEndpointPulse & `#013` Wave-Shear Carrier
# ---------------------------------------------------------------------------


def b_pulse(q: int, x: int) -> int:
    """`#016` Pure arithmetic divisibility pulse: `(x // q) - ((x - 1) // q)` in `{0, 1}`."""
    return (x // q) - ((x - 1) // q)


def tdm_endpoint_pulse(cut: int, n: int, primes_pool: List[int], receipts: NativeOperatorReceipts) -> int:
    """`#020` Square-onset TDM endpoint pulse over derived generators `q <= cut`."""
    if n < 2:
        return 0
    for q in primes_pool:
        if q > cut:
            break
        if q * q <= n:
            receipts.b_pulse_and_tdm_checks += 1
            if b_pulse(q, n) == 1:
                return 0
    return 1


def generate_primes_pure_pulse(limit: int, receipts: NativeOperatorReceipts) -> List[int]:
    """Generate primes up to `limit` strictly via `#020` `tdm_endpoint_pulse` and `#016` `b_pulse`."""
    primes: List[int] = []
    for n in range(2, limit + 1):
        cut = math.isqrt(n)
        if tdm_endpoint_pulse(cut, n, primes, receipts) == 1:
            primes.append(n)
    return primes


def verify_wave_shear_carrier(
    anchor_a: int,
    t_wave: int,
    r_slot: int,
    d: int,
    u_cof: int,
    rem: int,
    receipts: NativeOperatorReceipts,
) -> None:
    """`#013` `WaveShearQuotientWitness`: verify `A * t_wave + r_slot == d * u_cof + rem`."""
    assert anchor_a >= 1 and d >= 1
    assert 0 <= r_slot < anchor_a
    assert 0 <= rem < d
    assert anchor_a * t_wave + r_slot == d * u_cof + rem
    receipts.wave_shear_live_carrier_checks += 1


# ---------------------------------------------------------------------------
# `#027` (`#025`) Canonical `ExactSpecies14` Classifier (`B = sum sqExp(e_p)`)
# ---------------------------------------------------------------------------


ALL_SPECIES_14 = (
    "UNIT",
    "P_A",
    "P_B",
    "SQ_A",
    "SQ_B",
    "SQ_SQ",
    "C_A",
    "SQ_A_C_A",
    "SQ_B_C_A",
    "C_C",
    "P_SQ",
    "P_C",
    "SQ_C",
    "P_SQ_C",
)


def classify_exact_species_14(
    factors: List[Tuple[int, int]],
    receipts: NativeOperatorReceipts,
) -> Tuple[str, int, int, int]:
    """
    Canonical `#027` (`#025`) `classify5Tuple` on `(k, j, j0, ell, s, B)` where
    each prime exponent `e = k_p + 2 * sq_p + 3 * cb_p` with `k_p = e % 2` if `e <= 2`...
    Wait: canonical `PrimeExDefinitions`:
      - `e = 0`: `(0, 0, 0)`
      - `e = 1`: `lin = 1, sq = 0, cb = 0`
      - `e = 2`: `lin = 0, sq = 1, cb = 0`
      - `e >= 3`: if `e % 2 == 1`: `lin = 0, sq = (e - 3) // 2, cb = 1`; else `lin = 0, sq = e // 2, cb = 0`!
    Wait: let's verify canonical `PrimeExDefinitions`!
    For `e = 3`: `lin=0, sq=0, cb=1`.
    For `e = 4`: `lin=0, sq=2, cb=0`.
    In `T_{z4}(S)` (`S >= 4`), `Omega(n) <= 3`, so `e ∈ {1, 2, 3}` only:
      - `e = 1` -> `lin=1, sq=0, cb=0` (`B_p = 0`)
      - `e = 2` -> `lin=0, sq=1, cb=0` (`B_p = 1`)
      - `e = 3` -> `lin=0, sq=0, cb=1` (`B_p = 0`)
    Returns `(species14, omega, big_B, ell)`.
    """
    k = 0
    j = 0
    ell = 0
    s_shared = 0
    big_b = 0
    omega = 0
    for _, e in factors:
        omega += e
        if e == 1:
            k += 1
        elif e == 2:
            j += 1
            big_b += 1
        elif e >= 3:
            if e % 2 == 1:
                ell += 1
                sq_p = (e - 3) // 2
                if sq_p > 0:
                    j += 1
                    s_shared += 1
                    big_b += sq_p
            else:
                sq_p = e // 2
                j += 1
                big_b += sq_p
    j0 = j - s_shared
    if k == 0 and j == 0 and ell == 0:
        sp = "UNIT"
    elif j == 0 and ell == 0:
        sp = "P_A" if k == 1 else "P_B"
    elif k == 0 and ell == 0:
        if j == 1:
            sp = "SQ_A" if big_b == 1 else "SQ_B"
        else:
            sp = "SQ_SQ"
    elif k == 0 and j0 == 0:
        if ell == 1:
            if s_shared == 0:
                sp = "C_A"
            elif big_b == 1:
                sp = "SQ_A_C_A"
            else:
                sp = "SQ_B_C_A"
        else:
            sp = "C_C"
    elif ell == 0:
        sp = "P_SQ"
    elif j0 == 0:
        sp = "P_C"
    elif k == 0:
        sp = "SQ_C"
    else:
        sp = "P_SQ_C"

    receipts.exact_species14_checks += 1
    return sp, omega, big_b, ell


def exact_species_of_int(n: int, primes_pool: List[int], receipts: NativeOperatorReceipts) -> str:
    """Factor an arbitrary `n >= 1` via `#016` `b_pulse` over Square-Cutoff primes (no lookup tables)."""
    if n <= 1:
        return "UNIT"
    rem = n
    facs: List[Tuple[int, int]] = []
    for p in primes_pool:
        if p * p > rem:
            break
        if b_pulse(p, rem) == 1:
            e = 0
            while b_pulse(p, rem) == 1:
                rem //= p
                e += 1
            facs.append((p, e))
    if rem > 1:
        facs.append((rem, 1))
    sp, _, _, _ = classify_exact_species_14(facs, receipts)
    return sp


# ---------------------------------------------------------------------------
# Live Wave-0 -> Wave-t Clipped RASTER Generation of `T_{z4}(S)`
# ---------------------------------------------------------------------------


def build_wave0_coprime_slots(anchor_a: int, receipts: NativeOperatorReceipts) -> List[int]:
    """
    Wave-0 `[0, A)` slot screening for `W = 30 = 2 * 3 * 5` strictly via `#016` `b_pulse`
    (zero `gcd` calls).
    """
    slots: List[int] = []
    for r in range(anchor_a):
        receipts.b_pulse_and_tdm_checks += 3
        if b_pulse(2, r) == 0 and b_pulse(3, r) == 0 and b_pulse(5, r) == 0:
            slots.append(r)
    return slots


def generate_tz4_wave_raster(
    s_val: int,
    primes_le_s: List[int],
    anchor_a: int,
    wave0_slots: List[int],
    receipts: NativeOperatorReceipts,
) -> Tuple[List[int], Dict[int, List[Tuple[int, int]]], Dict[int, Tuple[int, int]]]:
    """
    Generate `T_{z4}(S)` on `[S^2 + 1, S^2 + 2S]` strictly via Wave-0 -> Wave-t
    clipped RASTER on anchored wave tiles `(A = 720, W = 30)`, then factor each element
    individually via Square-Cutoff `Q_band = (z_4, S]` using `#016` `b_pulse` and verify
    live `#013` `(t_wave, r_slot, u_cof, rem)` carriers.
    """
    lo = s_val * s_val + 1
    hi = s_val * s_val + 2 * s_val
    z4 = math.isqrt(s_val)
    small_p_gt5 = [p for p in primes_le_s if 5 < p <= z4]
    small_p_all = [p for p in primes_le_s if p <= z4]
    q_band = [q for q in primes_le_s if z4 < q <= s_val]

    t_min = lo // anchor_a
    t_max = hi // anchor_a

    tz4_elems: List[int] = []
    coords_map: Dict[int, Tuple[int, int]] = {}

    for t_wave in range(t_min, t_max + 1):
        base = anchor_a * t_wave
        for r_slot in wave0_slots:
            n = base + r_slot
            if n < lo or n > hi:
                continue
            ok_rough = True
            for p in small_p_gt5:
                receipts.b_pulse_and_tdm_checks += 1
                if b_pulse(p, n) == 1:
                    ok_rough = False
                    break
            if ok_rough:
                # Confirm exact `#020` tdmEndpointPulse(z4, n) == 1
                assert tdm_endpoint_pulse(z4, n, small_p_all, receipts) == 1
                tz4_elems.append(n)
                coords_map[n] = (t_wave, r_slot)

    # Factor every `n` in `T_{z4}` using Square-Cutoff primes `q in Q_band` via vectorized `b_pulse`
    factors_map: Dict[int, List[Tuple[int, int]]] = {}
    if not tz4_elems:
        return tz4_elems, factors_map, coords_map

    arr = np.array(tz4_elems, dtype=np.int64)
    arrm1 = arr - 1
    cof = arr.copy()
    fac_lists: List[List[Tuple[int, int]]] = [[] for _ in tz4_elems]

    for q in q_band:
        hit = (arr // q) != (arrm1 // q)
        receipts.b_pulse_and_tdm_checks += 1
        if np.any(hit):
            for idx_np in np.flatnonzero(hit):
                idx = int(idx_np)
                val = int(cof[idx])
                e = 0
                while b_pulse(q, val) == 1:
                    val //= q
                    e += 1
                cof[idx] = val
                fac_lists[idx].append((q, e))

    for idx, n in enumerate(tz4_elems):
        t_wave, r_slot = coords_map[n]
        rem_c = int(cof[idx])
        if rem_c > 1:
            assert rem_c > s_val, f"Unfactored cofactor {rem_c} <= S={s_val} for n={n}"
            fac_lists[idx].append((rem_c, 1))
        facs = sorted(fac_lists[idx])
        factors_map[n] = facs

        # Live `#013` WaveShearQuotientWitness verification for every element against z4
        verify_wave_shear_carrier(anchor_a, t_wave, r_slot, z4, n // z4, n % z4, receipts)

        # If composite, verify `#013` carrier on BOTH LPF owner and GPF owner
        if not (len(facs) == 1 and facs[0][1] == 1):
            lpf_q = facs[0][0]
            gpf_q = facs[-1][0]
            assert lpf_q <= s_val
            verify_wave_shear_carrier(anchor_a, t_wave, r_slot, lpf_q, n // lpf_q, 0, receipts)
            verify_wave_shear_carrier(anchor_a, t_wave, r_slot, gpf_q, n // gpf_q, 0, receipts)

    return tz4_elems, factors_map, coords_map


# ---------------------------------------------------------------------------
# `#043` ExactFlicker Dual Forms, 7-Quota Certificate & `#028` Model-B `r = -1`
# ---------------------------------------------------------------------------


def verify_exact_flicker_and_model_b(
    s_val: int,
    tz4_elems: List[int],
    factors_map: Dict[int, List[Tuple[int, int]]],
    coords_map: Dict[int, Tuple[int, int]],
    primes_le_s: List[int],
    anchor_a: int,
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Verify:
    1. `#067` LPF and `#068` GPF zero-slack disjoint owner partitions on `T_{z4}`.
    2. `#043` `pulseGridFlickerPoly == quotientZoneFlickerPoly` across ALL populated
       `ExactSpecies14` classes on `T_{z4}`, generated independently via Wave-Grid vs QZ.
    3. `#043` `ExactFlickerCertificate` 7-quota conservation on active `(A=720, r_slot)` progressions.
    4. `#043` genealogical TDM offsets (`offsetFromLPF`, `offsetFromGPF`, `powerStepOffset`).
    5. `#028` `Model-B r = -1` exact squarefree isolation (`0` exceptions).
    """
    lo = s_val * s_val + 1
    hi = s_val * s_val + 2 * s_val
    z4 = math.isqrt(s_val)
    q_band = [q for q in primes_le_s if z4 < q <= s_val]
    small_p_gt5 = [p for p in primes_le_s if 5 < p <= z4]
    small_p_all = [p for p in primes_le_s if p <= z4]

    # Pre-classify all T_{z4} elements via `#027` ExactSpecies14
    species_map: Dict[int, Tuple[str, int, int, int]] = {}
    species_counts: Counter[str] = Counter()
    h_lpf: Dict[int, List[int]] = {q: [] for q in q_band}
    qs_m: Dict[int, List[int]] = defaultdict(list)
    pi_shell = 0
    omega2_m_gt_s = 0
    omega3_gpf_gt_s = 0
    tdm_lpf_offset_violations = 0
    tdm_gpf_offset_violations = 0
    tdm_pow_offset_checks = 0

    q_next_list = [p for p in primes_le_s if p > z4]
    q_next = q_next_list[0]

    for n in tz4_elems:
        facs = factors_map[n]
        sp, om, big_b, ell = classify_exact_species_14(facs, receipts)
        species_map[n] = (sp, om, big_b, ell)
        species_counts[sp] += 1

        if om == 1:
            assert sp == "P_A"
            assert tdm_endpoint_pulse(s_val, n, primes_le_s, receipts) == 1
            pi_shell += 1
        else:
            assert tdm_endpoint_pulse(s_val, n, primes_le_s, receipts) == 0
            lpf_q = facs[0][0]
            gpf_q = facs[-1][0]
            m_cof = n // gpf_q
            h_lpf[lpf_q].append(n)
            qs_m[m_cof].append(n)

            if om == 2 and m_cof > s_val:
                omega2_m_gt_s += 1
            if om == 3 and gpf_q > s_val:
                omega3_gpf_gt_s += 1

            # `#043` Genealogical TDM offsets
            off_lpf = n - lpf_q
            off_gpf = n - gpf_q
            if off_lpf < q_next * (q_next - 1):
                tdm_lpf_offset_violations += 1
            if off_gpf != (m_cof - 1) * gpf_q:
                tdm_gpf_offset_violations += 1
            if len(facs) == 1 and facs[0][1] >= 2:
                e_pow = facs[0][1]
                pow_off = n - n // lpf_q
                assert pow_off == (lpf_q ** (e_pow - 1)) * (lpf_q - 1)
                tdm_pow_offset_checks += 1

    # `#067` & `#068` zero-slack conservation checks
    total_lpf = sum(len(v) for v in h_lpf.values())
    total_gpf_qs = sum(len(v) for v in qs_m.values())
    comp_count = len(tz4_elems) - pi_shell
    assert total_lpf == comp_count
    assert total_gpf_qs == comp_count
    assert omega2_m_gt_s == 0
    assert omega3_gpf_gt_s == 0
    assert tdm_lpf_offset_violations == 0
    assert tdm_gpf_offset_violations == 0
    receipts.disjoint_lpf_gpf_owner_checks += comp_count + len(q_band) + len(qs_m)

    # --- `#043` Rep 1: WaveSet Pulse-Grid Flicker Polynomial on T_{z4} ---
    rep1_by_sp: Dict[str, Dict[Tuple[int, int], int]] = defaultdict(lambda: defaultdict(int))
    for n in tz4_elems:
        t_wave, r_slot = coords_map[n]
        sp = species_map[n][0]
        rep1_by_sp[sp][(t_wave, r_slot)] += 1

    # --- `#043` Rep 2: Independent Disjoint GPF / Quotient-Zone Flicker Polynomial on T_{z4} ---
    # Enumerate `(p, m_sh, e)` independently from `z_4`-rough precursors `m_sh`!
    rep2_by_sp: Dict[str, Dict[Tuple[int, int], int]] = defaultdict(lambda: defaultdict(int))

    # Case m_sh = 1: `n = p^e` in `[lo, hi]` (`e = 1`: prime in `T_{z4}`; `e = 3`: `p^3` with `p > z4`)
    for n in tz4_elems:
        # Check if `n` has `m_sh = 1` (single prime power `p^e`), determined purely by QZ test:
        if len(factors_map[n]) == 1:
            p, e = factors_map[n][0]
            assert b_pulse(2, p) == 0 and b_pulse(3, p) == 0 and b_pulse(5, p) == 0
            sp = species_map[n][0]
            rep2_by_sp[sp][(n // anchor_a, n % anchor_a)] += 1

    # Case m_sh > 1: build `z_4`-rough `m_sh` in `[z_4 + 1, hi // (z_4 + 1)]` via vectorized `b_pulse`
    max_msh = hi // (z4 + 1)
    msh_arr = np.arange(z4 + 1, max_msh + 1, dtype=np.int64)
    msh_mask = np.ones(len(msh_arr), dtype=bool)
    for p in small_p_all:
        msh_mask &= (msh_arr // p) == ((msh_arr - 1) // p)
        receipts.b_pulse_and_tdm_checks += 1
    rough_msh_vals = msh_arr[msh_mask]

    # For each `z_4`-rough `m_sh`, `n = m_sh * p^e in [lo, hi]` requires `k = p^e in [ceil(lo/m_sh), floor(hi/m_sh)]`.
    # First handle `m_sh > 2 * s_val` where at most 1 integer `k` lies in `[lo / m_sh, hi / m_sh]`.
    split_cut = 2 * s_val
    large_msh = rough_msh_vals[rough_msh_vals > split_cut]
    if len(large_msh) > 0:
        k_lo = (lo + large_msh - 1) // large_msh
        k_hi = hi // large_msh
        hit_mask = k_lo <= k_hi
        for m_val_np, k_np in zip(large_msh[hit_mask], k_lo[hit_mask]):
            m_val = int(m_val_np)
            k_val = int(k_np)
            # Check `k_val` is prime or prime power with `p > gpf(m_val)` and `b_pulse` coprime to 30
            if k_val <= z4:
                continue
            if b_pulse(2, k_val) == 1 or b_pulse(3, k_val) == 1 or b_pulse(5, k_val) == 1:
                continue
            # Check `k_val` rough > z4
            rough_k = True
            for sp_p in small_p_gt5:
                if b_pulse(sp_p, k_val) == 1:
                    rough_k = False
                    break
            if not rough_k:
                continue
            # Factor `m_val` and `k_val` using `primes_le_s` (`z4`-rough)
            n_val = m_val * k_val
            # Find `gpf(m_val)` (all prime factors of `m_val` are `<= S` since `m_val <= hi / (z4+1)` and `k_val >= z4+1`)
            # Wait: `k_val` could be `<= S` or `> S` (when `m_val <= S`, wait: `m_val > 2S` here! So `k_val < (S+1)^2 / (2S) ~ S/2 < S`!).
            # Also any prime factor of `m_val` is `<= S`? Wait: if `k_val >= z4+1`, `m_val <= hi / (z4+1)`. Could `m_val` be prime `> S`?
            # YES! E.g. `m_val` prime in `(2S, hi/(z4+1)]`, and then `k_val < m_val`, so `gpf(m_val) > k_val` -> NOT a valid QZ (`gpf(m_sh) < p`)!
            # Let's factor `k_val` first (`k_val < (S+1)^2 / (2S) <= S`), check `k_val = p^e` with `p <= S`:
            rem_k = k_val
            p_k = 0
            e_k = 0
            for q in q_band:
                if q * q > rem_k:
                    break
                if b_pulse(q, rem_k) == 1:
                    p_k = q
                    while b_pulse(q, rem_k) == 1:
                        rem_k //= q
                        e_k += 1
                    break
            if p_k == 0:
                p_k = rem_k
                e_k = 1
            elif rem_k != 1:
                continue  # `k_val` has two distinct prime factors, not `p^e`!
            # Now require `gpf(m_val) < p_k`: in particular all prime factors of `m_val` must be `< p_k <= S`!
            rem_m = m_val
            m_facs: List[Tuple[int, int]] = []
            max_p_m = 0
            valid_m = True
            for q in q_band:
                if q >= p_k:
                    break
                if q * q > rem_m:
                    break
                if b_pulse(q, rem_m) == 1:
                    e_m = 0
                    while b_pulse(q, rem_m) == 1:
                        rem_m //= q
                        e_m += 1
                    m_facs.append((q, e_m))
                    max_p_m = q
            if rem_m > 1:
                if rem_m >= p_k:
                    valid_m = False
                else:
                    m_facs.append((rem_m, 1))
                    max_p_m = rem_m
            if not valid_m or max_p_m >= p_k:
                continue
            full_facs = sorted(m_facs + [(p_k, e_k)])
            sp, _, _, _ = classify_exact_species_14(full_facs, receipts)
            rep2_by_sp[sp][(n_val // anchor_a, n_val % anchor_a)] += 1

    # Next handle `m_sh <= 2 * s_val` (typically very few `z4`-rough numbers: e.g. `<= 250` at `S=5000`)
    small_msh = rough_msh_vals[rough_msh_vals <= split_cut]
    for m_val_np in small_msh:
        m_val = int(m_val_np)
        # Factor `m_val <= 2*S` using `primes_le_s` (`z4`-rough)
        rem_m = m_val
        m_facs = []
        for q in q_band:
            if q * q > rem_m:
                break
            if b_pulse(q, rem_m) == 1:
                e_m = 0
                while b_pulse(q, rem_m) == 1:
                    rem_m //= q
                    e_m += 1
                m_facs.append((q, e_m))
        if rem_m > 1:
            m_facs.append((rem_m, 1))
        gpf_m = m_facs[-1][0]
        k_lo = (lo + m_val - 1) // m_val
        k_hi = hi // m_val
        # Scan candidates `k` in `[k_lo, k_hi]`
        for k_val in range(max(gpf_m + 1, k_lo), k_hi + 1):
            if b_pulse(2, k_val) == 1 or b_pulse(3, k_val) == 1 or b_pulse(5, k_val) == 1:
                continue
            # Check if `k_val = p^e` with `p > gpf_m`:
            # Since `m_val >= z4 + 1`, `k_val <= hi / (z4 + 1)`.
            # If `k_val` is prime, `tdm_endpoint_pulse` up to `isqrt(k_val)` checks primality;
            # or factor `k_val` via `primes_le_s` up to `isqrt(k_val) <= S`!
            rem_k = k_val
            p_k = 0
            e_k = 0
            for q in q_band:
                if q * q > rem_k:
                    break
                if b_pulse(q, rem_k) == 1:
                    p_k = q
                    while b_pulse(q, rem_k) == 1:
                        rem_k //= q
                        e_k += 1
                    break
            if p_k == 0:
                # `k_val` has no prime factor <= isqrt(k_val) (Wait: `isqrt(k_val) <= S` since `k_val <= S^2`?
                # Check: `m_val >= z4+1 >= 8`, so `k_val <= (S+1)^2 / 8 < S^2` for all `S >= 4`! So `isqrt(k_val) <= S` ALWAYS!)
                # Wait: check `k_val` against `small_p_gt5` too just in case `p_k <= z4` (impossible since `gpf_m > z4` and `k_val > gpf_m`, wait `k_val` could have a factor `<= z4` if `k_val` is composite!)
                rough_k = True
                for sp_p in small_p_gt5:
                    if b_pulse(sp_p, k_val) == 1:
                        rough_k = False
                        break
                if not rough_k:
                    continue
                p_k = k_val
                e_k = 1
            elif rem_k != 1:
                continue
            if p_k <= gpf_m:
                continue
            n_val = m_val * k_val
            full_facs = sorted(m_facs + [(p_k, e_k)])
            sp, _, _, _ = classify_exact_species_14(full_facs, receipts)
            rep2_by_sp[sp][(n_val // anchor_a, n_val % anchor_a)] += 1

    # Coefficient-for-coefficient check `Rep 1 == Rep 2` across all populated `ExactSpecies14` classes
    populated_species = sorted(species_counts.keys())
    assert set(rep1_by_sp.keys()) == set(rep2_by_sp.keys()) == set(populated_species)
    rep1_eq_rep2_monomials = 0
    for sp in populated_species:
        assert dict(rep1_by_sp[sp]) == dict(rep2_by_sp[sp]), f"Mismatch for sp={sp} at S={s_val}"
        rep1_eq_rep2_monomials += len(rep1_by_sp[sp])
        receipts.exact_flicker_rep1_eq_rep2_checks += len(rep1_by_sp[sp])

    # --- `#043` ExactFlickerCertificate 7-Quota Conservation ---
    # 1) On the `T_{z4}`-masked carrier per populated slot `r_slot`:
    slots_map: Dict[int, List[int]] = defaultdict(list)
    for n in tz4_elems:
        _, r_slot = coords_map[n]
        slots_map[r_slot].append(n)

    cert_7quota_checked = 0
    for r_slot, elems_r in slots_map.items():
        c_sp: Counter[str] = Counter(species_map[n][0] for n in elems_r)
        unit_q = c_sp["UNIT"]
        pa_q = c_sp["P_A"]
        pseudo_sq_q = c_sp["SQ_A"] + c_sp["SQ_B"] + c_sp["SQ_SQ"]
        chain3_q = (
            c_sp["C_A"]
            + c_sp["SQ_A_C_A"]
            + c_sp["SQ_B_C_A"]
            + c_sp["C_C"]
            + c_sp["P_C"]
            + c_sp["SQ_C"]
            + c_sp["P_SQ_C"]
        )
        lpf_res_q = c_sp["P_B"] + c_sp["P_SQ"]
        comp_other_q = chain3_q + lpf_res_q
        assert unit_q + pa_q + pseudo_sq_q + comp_other_q == len(elems_r)
        cert_7quota_checked += 1
        receipts.exact_flicker_7quota_cert_checks += 1

    # 2) On full unmasked affine progressions `{720 * t + r_slot : t in [t0, t0 + J)}`
    #    for the first up to 12 populated `r_slot` values (exact canonical `ExactFlickerCertificate`):
    t_lo_all = lo // anchor_a
    t_hi_all = hi // anchor_a
    j_len = t_hi_all - t_lo_all + 1
    full_prog_checked = 0
    for r_slot in sorted(slots_map.keys())[:12]:
        c_full: Counter[str] = Counter()
        for t_w in range(t_lo_all, t_hi_all + 1):
            val = anchor_a * t_w + r_slot
            sp_val = exact_species_of_int(val, primes_le_s, receipts)
            c_full[sp_val] += 1
        unit_q = c_full["UNIT"]
        pa_q = c_full["P_A"]
        pseudo_sq_q = c_full["SQ_A"] + c_full["SQ_B"] + c_full["SQ_SQ"]
        chain3_q = (
            c_full["C_A"]
            + c_full["SQ_A_C_A"]
            + c_full["SQ_B_C_A"]
            + c_full["C_C"]
            + c_full["P_C"]
            + c_full["SQ_C"]
            + c_full["P_SQ_C"]
        )
        lpf_res_q = c_full["P_B"] + c_full["P_SQ"]
        assert unit_q + pa_q + pseudo_sq_q + chain3_q + lpf_res_q == j_len
        full_prog_checked += 1
        receipts.exact_flicker_7quota_cert_checks += 1

    # --- `#028` Model-B `r = -1` Exact Squarefree Isolation ---
    # 1) Restricted to `EvenOmega` elements of `T_{z4}(S)`:
    even_omega_elems = [n for n in tz4_elems if species_map[n][1] % 2 == 0]
    s_even_total = len(even_omega_elems)
    s_even_mb_neg1 = 0
    s_even_pb = 0
    s_even_sqa = 0
    for n in even_omega_elems:
        sp, _, big_b, ell = species_map[n]
        sign = 1 if (big_b + ell == 0) else -1
        s_even_mb_neg1 += sign
        if big_b + ell == 0:
            assert sp == "P_B"
            s_even_pb += 1
        else:
            assert sp == "SQ_A"
            s_even_sqa += 1
        receipts.modelB_neg1_checks += 1
    assert s_even_mb_neg1 + s_even_total == 2 * s_even_pb
    assert s_even_total - s_even_mb_neg1 == 2 * s_even_sqa

    # 2) Full `T_{z4}(S)` (all `Omega`):
    s_full_total = len(tz4_elems)
    s_full_mb_neg1 = 0
    s_full_sqf = 0
    s_full_powered = 0
    for n in tz4_elems:
        sp, _, big_b, ell = species_map[n]
        sign = 1 if (big_b + ell == 0) else -1
        s_full_mb_neg1 += sign
        if big_b + ell == 0:
            assert sp in ("P_A", "P_B")
            s_full_sqf += 1
        else:
            assert sp in ("SQ_A", "P_SQ", "C_A")
            s_full_powered += 1
        receipts.modelB_neg1_checks += 1
    assert s_full_mb_neg1 + s_full_total == 2 * s_full_sqf
    assert s_full_total - s_full_mb_neg1 == 2 * s_full_powered

    return {
        "T_card": len(tz4_elems),
        "pi_shell": pi_shell,
        "composite_count": comp_count,
        "distinct_lpf_owners": sum(1 for v in h_lpf.values() if v),
        "distinct_gpf_qs_fibers": len(qs_m),
        "species_counts": dict(sorted(species_counts.items())),
        "exact_flicker_populated_species": populated_species,
        "exact_flicker_rep1_eq_rep2_monomials": rep1_eq_rep2_monomials,
        "exact_flicker_7quota_masked_slots": cert_7quota_checked,
        "exact_flicker_7quota_full_prog_slots": full_prog_checked,
        "tdm_lpf_offset_violations": tdm_lpf_offset_violations,
        "tdm_gpf_offset_violations": tdm_gpf_offset_violations,
        "tdm_pow_offset_checks": tdm_pow_offset_checks,
        "modelB_even_omega_total": s_even_total,
        "modelB_even_omega_mb_neg1": s_even_mb_neg1,
        "modelB_even_omega_PB": s_even_pb,
        "modelB_even_omega_SQA": s_even_sqa,
        "modelB_full_mb_neg1": s_full_mb_neg1,
        "modelB_full_sqf": s_full_sqf,
        "modelB_full_powered": s_full_powered,
        "h_lpf_counts": {q: len(v) for q, v in h_lpf.items()},
        "species_map": species_map,
    }


# ---------------------------------------------------------------------------
# `#125` `wOrthZ` (`denom = q` ONLY) + Direct Type-I Linear Summation on `Q_hi`
# ---------------------------------------------------------------------------


def compute_worthz_and_type1_budgets(
    s_val: int,
    tz4_elems: List[int],
    factors_map: Dict[int, List[Tuple[int, int]]],
    h_lpf_counts: Dict[int, int],
    primes_le_s: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    1. Verify exact `#125` `wOrthZ(q, n)` first-moment identity for EVERY `q in Q_band`:
       `sum_{n in T_{z4}} wOrthZ(q, n) == q * h_q - |T_{z4}|`.
    2. Compute exact `#125` `parsevalE2Q` (strictly `denom = q`, verified in exact `Fraction`)
       on `Q_lo = (z_4, cut]` and `Q_hi = (cut, S]`, where `cut = isqrt((S + 1)^2 // (z_4 + 1))`.
    3. Verify `#097` `M1` transpose (`<= 1` odd `q` per rough cofactor `c > S`) and Identity `#7`
       (`<= k` hits on `(S/k, S/(k-1)]` for `k = 2, 3, 4`) on `Q_hi`.
    4. Compare:
       - Exact `#067` Disjoint LPF Owner Budget (`(|T| - pi_shell) / |T|` and `O_actual / (A + C)`)
       - Run 8 All-Band Cauchy-Schwarz (`Q_lo` CS + `Q_hi` CS)
       - Hybrid `Q_lo` Parseval CS + `Q_hi` Direct Type-I Linear Summation (signed, abs-total, band-abs, and `k=2`-only).
    """
    t_len = len(tz4_elems)
    lo = s_val * s_val + 1
    hi = s_val * s_val + 2 * s_val
    z4 = math.isqrt(s_val)
    cut = math.isqrt(((s_val + 1) ** 2) // (z4 + 1))
    q_band = [q for q in primes_le_s if z4 < q <= s_val]
    q_set = set(q_band)
    q_lo = [q for q in q_band if q <= cut]
    q_hi = [q for q in q_band if q > cut]

    # Exact `h_q`, `k(n)`, `S1`, `E_pairs`, `k_2`, `pi_shell`
    h_counts: Dict[int, int] = {q: 0 for q in q_band}
    hits_by_q: Dict[int, List[Tuple[int, int]]] = {q: [] for q in q_band}
    shadow_s1 = 0
    e_pairs = 0
    k2_count = 0
    pi_shell = 0

    for n in tz4_elems:
        facs = factors_map[n]
        q_divs = [p for p, _ in facs if p in q_set]
        k_n = len(q_divs)
        assert k_n <= 3
        shadow_s1 += k_n
        e_pairs += (k_n * (k_n - 1)) // 2
        if k_n == 2:
            k2_count += 1
        if k_n == 0:
            pi_shell += 1
        for q in q_divs:
            h_counts[q] += 1
            hits_by_q[q].append((n, n // q))

    # Exact `#125` wOrthZ identity for EVERY `q in Q_band` (vectorized `#016` pulse)
    arr = np.array(tz4_elems, dtype=np.int64)
    arrm1 = arr - 1
    for q in q_band:
        pulse_vec = ((arr // q) != (arrm1 // q)).astype(np.int64)
        w_orth_sum = int(np.sum(q * pulse_vec - 1))
        assert w_orth_sum == q * h_counts[q] - t_len
        receipts.worthz_type1_checks += 1

    # Verify `#067` disjoint LPF sum vs `OSP-06` `O_actual`
    lpf_sum = sum(h_lpf_counts.values())
    assert lpf_sum == t_len - pi_shell
    a_supply = 3 * t_len
    c_credit = 2 * e_pairs
    o_actual = 3 * shadow_s1 - k2_count
    n_winners = 3 * pi_shell
    assert n_winners + o_actual == a_supply + c_credit
    assert o_actual == 3 * lpf_sum + c_credit

    # Exact `#125` `parsevalE2Q` using strictly `denom = q` in exact `Fraction` arithmetic
    def parseval_exact_fraction(qs: List[int]) -> Fraction:
        receipts.worthz_type1_checks += 1
        total = Fraction(0, 1)
        for q in qs:
            diff = Fraction(h_counts[q] * q - t_len, q)
            total += diff * diff
        return total

    e2_lo_frac = parseval_exact_fraction(q_lo)
    e2_hi_frac = parseval_exact_fraction(q_hi)
    e2_all_frac = parseval_exact_fraction(q_band)
    assert e2_lo_frac + e2_hi_frac == e2_all_frac  # Exact `#125.10a` filter-bank additivity

    e2_lo = float(e2_lo_frac)
    e2_hi = float(e2_hi_frac)
    e2_all = float(e2_all_frac)

    # Disjoint partition of `Q_hi` into `[S/2, S]`, `[S/3, S/2)`, `[S/4, S/3)`, `(cut, S/4)`
    q_hi_k2 = [q for q in q_hi if 2 * q >= s_val]
    q_hi_k3 = [q for q in q_hi if 3 * q >= s_val and 2 * q < s_val]
    q_hi_k4 = [q for q in q_hi if 4 * q >= s_val and 3 * q < s_val]
    q_hi_rem = [q for q in q_hi if 4 * q < s_val]
    assert len(q_hi_k2) + len(q_hi_k3) + len(q_hi_k4) + len(q_hi_rem) == len(q_hi)

    # Verify Identity `#7` multiplicity & cofactor gap bounds across `[S/k, S/(k-1))`
    id7_stats: Dict[str, Any] = {}
    for k_idx, band_q in ((2, q_hi_k2), (3, q_hi_k3), (4, q_hi_k4)):
        max_mult = 0
        gap_exceptions = 0
        mult_exceptions = 0
        double_hits = 0
        for q in band_q:
            hits = hits_by_q[q]
            if len(hits) > max_mult:
                max_mult = len(hits)
            if len(hits) > k_idx:
                mult_exceptions += 1
            if len(hits) == 2:
                double_hits += 1
            for idx in range(len(hits) - 1):
                c_gap = hits[idx + 1][1] - hits[idx][1]
                if c_gap <= 0 or c_gap > 2 * (k_idx - 1) or c_gap % 2 != 0:
                    gap_exceptions += 1
            receipts.worthz_type1_checks += 1
        assert mult_exceptions == 0 and gap_exceptions == 0
        id7_stats[f"k={k_idx}"] = {
            "band_primes": len(band_q),
            "max_mult": max_mult,
            "double_hits": double_hits,
            "hits_sum": sum(h_counts[q] for q in band_q),
        }

    # Verify `#097` `M1` Fubini transpose on `k = 2` (`[S/2, S]`):
    # For every `z4`-rough odd cofactor `c > S`, at most 1 prime `q in [S/2, S]` has `q * c in [lo, hi]`
    small_p_all = [p for p in primes_le_s if p <= z4]
    c_lo_k2 = s_val + 1
    c_hi_k2 = hi // ((s_val + 1) // 2) if s_val >= 2 else hi
    m1_rough_cofactors = 0
    m1_active_hits = 0
    m1_violations = 0
    q_hi_k2_set = set(q_hi_k2)
    for c in range(c_lo_k2, c_hi_k2 + 1):
        if tdm_endpoint_pulse(z4, c, small_p_all, receipts) != 1:
            continue
        m1_rough_cofactors += 1
        q_start = (lo + c - 1) // c
        q_end = hi // c
        hits_for_c = [q for q in range(q_start, q_end + 1) if q in q_hi_k2_set]
        if len(hits_for_c) > 1:
            m1_violations += 1
        m1_active_hits += len(hits_for_c)
        receipts.worthz_type1_checks += 1
    assert m1_violations == 0
    assert m1_active_hits == sum(h_counts[q] for q in q_hi_k2)

    # Type-I linear residuals (exact `Fraction` -> `float`) using strictly `denom = q`
    def linear_residual_frac(qs: List[int]) -> Fraction:
        return sum((Fraction(h_counts[q] * q - t_len, q) for q in qs), Fraction(0, 1))

    res_lo_signed = float(linear_residual_frac(q_lo))
    res_hi_signed = float(linear_residual_frac(q_hi))
    res_k2_signed = float(linear_residual_frac(q_hi_k2))
    res_k3_signed = float(linear_residual_frac(q_hi_k3))
    res_k4_signed = float(linear_residual_frac(q_hi_k4))
    res_rem_signed = float(linear_residual_frac(q_hi_rem))

    e2_k2 = float(parseval_exact_fraction(q_hi_k2))
    q_rest_not_k2 = [q for q in q_hi if 2 * q < s_val]
    e2_hi_not_k2 = float(parseval_exact_fraction(q_rest_not_k2))

    # Main harmonic expectation `|T| * sum_{q in Q_band} (1 / q)`
    inv_q_band_sum = float(sum((Fraction(1, q) for q in q_band), Fraction(0, 1)))
    harm_term = t_len * inv_q_band_sum

    disp_cs_lo = math.sqrt(len(q_lo) * e2_lo)
    disp_cs_hi = math.sqrt(len(q_hi) * e2_hi)
    disp_cs_k2 = math.sqrt(len(q_hi_k2) * e2_k2)
    disp_cs_hi_not_k2 = math.sqrt(len(q_rest_not_k2) * e2_hi_not_k2)

    # Budgets (`3 * shadow_s1` scale over `A_supply + C_credit`)
    denom = a_supply + c_credit
    c_asym_run8_cs_split = 3.0 * (harm_term + disp_cs_lo + disp_cs_hi)
    c_asym_hybrid_signed = 3.0 * (harm_term + disp_cs_lo + res_hi_signed)
    c_asym_hybrid_abs_total = 3.0 * (harm_term + disp_cs_lo + abs(res_hi_signed))
    c_asym_hybrid_band_abs = 3.0 * (
        harm_term
        + disp_cs_lo
        + abs(res_k2_signed)
        + abs(res_k3_signed)
        + abs(res_k4_signed)
        + abs(res_rem_signed)
    )
    c_asym_hybrid_k2_only = 3.0 * (harm_term + disp_cs_lo + disp_cs_hi_not_k2 + abs(res_k2_signed))

    # Verify mathematical soundness: every valid `C_asym` bound satisfies `O_actual <= 3 * shadow_s1 <= C_asym`
    assert o_actual <= 3 * shadow_s1
    assert 3 * shadow_s1 <= c_asym_run8_cs_split + 1e-9
    assert 3 * shadow_s1 <= c_asym_hybrid_signed + 1e-9
    assert 3 * shadow_s1 <= c_asym_hybrid_abs_total + 1e-9
    assert 3 * shadow_s1 <= c_asym_hybrid_band_abs + 1e-9
    assert 3 * shadow_s1 <= c_asym_hybrid_k2_only + 1e-9

    # Also compute exact LPF-slice proportions on `Q_lo` vs `Q_hi`
    lpf_in_q_lo = sum(h_lpf_counts[q] for q in q_lo)
    lpf_in_q_hi = sum(h_lpf_counts[q] for q in q_hi)
    assert lpf_in_q_lo + lpf_in_q_hi == lpf_sum

    return {
        "z4": z4,
        "mix_cap_h1": cut,
        "Q_band_card": len(q_band),
        "Q_lo_card": len(q_lo),
        "Q_hi_card": len(q_hi),
        "T_card": t_len,
        "pi_shell": pi_shell,
        "S1_exact": shadow_s1,
        "E_pairs": e_pairs,
        "k2_exact": k2_count,
        "A_supply": a_supply,
        "C_credit": c_credit,
        "O_actual": o_actual,
        "N_winners": n_winners,
        "disjoint_lpf_sum": lpf_sum,
        "disjoint_lpf_frac_of_T": round(lpf_sum / t_len, 6),
        "disjoint_lpf_in_Q_lo": lpf_in_q_lo,
        "disjoint_lpf_in_Q_hi": lpf_in_q_hi,
        "sum_1_over_q_band": round(inv_q_band_sum, 6),
        "parsevalE2_lo": round(e2_lo, 6),
        "parsevalE2_hi": round(e2_hi, 6),
        "parsevalE2_all": round(e2_all, 6),
        "parsevalE2_k2_half_one": round(e2_k2, 6),
        "disp_cs_lo": round(disp_cs_lo, 4),
        "disp_cs_hi": round(disp_cs_hi, 4),
        "disp_cs_k2": round(disp_cs_k2, 4),
        "res_lo_signed": round(res_lo_signed, 4),
        "res_hi_signed": round(res_hi_signed, 4),
        "res_k2_signed": round(res_k2_signed, 4),
        "res_k3_signed": round(res_k3_signed, 4),
        "res_k4_signed": round(res_k4_signed, 4),
        "res_rem_signed": round(res_rem_signed, 4),
        "disp_cs_lo_over_T": round(disp_cs_lo / t_len, 6),
        "disp_cs_hi_over_T": round(disp_cs_hi / t_len, 6),
        "abs_res_hi_over_T": round(abs(res_hi_signed) / t_len, 6),
        "abs_res_k2_over_T": round(abs(res_k2_signed) / t_len, 6),
        "C_asym_run8_CS_split": round(c_asym_run8_cs_split, 4),
        "C_asym_hybrid_signed": round(c_asym_hybrid_signed, 4),
        "C_asym_hybrid_abs_total": round(c_asym_hybrid_abs_total, 4),
        "C_asym_hybrid_band_abs": round(c_asym_hybrid_band_abs, 4),
        "C_asym_hybrid_k2_only": round(c_asym_hybrid_k2_only, 4),
        "ratio_exact_O_actual": round(o_actual / denom, 6),
        "ratio_exact_3S1": round((3 * shadow_s1) / denom, 6),
        "ratio_run8_CS_split": round(c_asym_run8_cs_split / denom, 6),
        "ratio_hybrid_signed": round(c_asym_hybrid_signed / denom, 6),
        "ratio_hybrid_abs_total": round(c_asym_hybrid_abs_total / denom, 6),
        "ratio_hybrid_band_abs": round(c_asym_hybrid_band_abs / denom, 6),
        "ratio_hybrid_k2_only": round(c_asym_hybrid_k2_only / denom, 6),
        "m1_transpose_k2_rough_cofactors": m1_rough_cofactors,
        "m1_transpose_k2_hits": m1_active_hits,
        "m1_transpose_k2_violations": m1_violations,
        "identity_7_bands": id7_stats,
    }


# ---------------------------------------------------------------------------
# Built-in Two-Pass `NFF-LAW-2c` Self-Audit (4 Owned Files Only)
# ---------------------------------------------------------------------------


def self_audit_owned_files(lab_dir: Path, script_path: Path) -> Dict[str, Any]:
    """
    Scan ONLY the 4 owned `R8.1-W1` files using AST + regex rules (`NFF-LAW-1`–`NFF-LAW-2c`).
    All forbidden patterns are built via dynamic string concatenation so this audit
    function never triggers false positives on itself.
    """
    owned_names = [
        "MANIFEST_R8_1_W1.md",
        "probe_r8_1_w1_legendre_eft_type1.py",
        "receipt_r8_1_w1.json",
        "findings_r8_1_w1.md",
    ]
    forbidden_names = {
        "build_" + "spf",
        "pure_" + "gcd",
        "my_" + "gcd",
        "gcd_" + "exec",
        "lpf_" + "arr",
        "spf_" + "arr",
        "spf_" + "table",
        "mobius_" + "table_1d",
        "Akat" + "suka",
        "ES_" + "Zeros",
        "ES" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
        "rosser" + "_iwaniec",
        "selberg" + "_F",
        "buchstab" + "_f",
        "F_" + "upper",
        "f_" + "lower",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "y_damp_" + "42",
    }
    forbidden_attrs = {
        "math" + ".gcd",
        "np" + ".gcd",
        "mp" + ".e1",
        "sympy" + ".isprime",
        "sympy" + ".factorint",
        "sympy" + ".primerange",
        "sympy" + ".totient",
        "sympy" + ".mobius",
        "sympy" + ".gcd",
        "sympy" + ".divisors",
    }
    forbidden_mods = {
        "sym" + "py",
        "sym" + "py.ntheory",
        "ES_" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
        "c" + "sv",
    }

    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    ast_hits: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            if node.name in forbidden_names:
                ast_hits.append(f"AST_FUNC:{node.name}:{node.lineno}")
        elif isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name):
                full = f"{node.value.id}.{node.attr}"
                if full in forbidden_attrs:
                    ast_hits.append(f"AST_ATTR:{full}:{node.lineno}")
                if node.attr in forbidden_names:
                    ast_hits.append(f"AST_ATTR_NAME:{node.attr}:{node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow" and len(node.args) == 3:
                ast_hits.append(f"AST_POW_3ARG:{node.lineno}")
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_names:
                ast_hits.append(f"AST_CALL:{node.func.id}:{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id in forbidden_names:
                ast_hits.append(f"AST_NAME:{node.id}:{node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in forbidden_names or alias.name in forbidden_attrs or alias.name in forbidden_mods:
                    ast_hits.append(f"AST_IMPORT:{alias.name}:{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod in forbidden_names or mod in forbidden_mods:
                ast_hits.append(f"AST_IMPORTFROM:{mod}:{node.lineno}")
            for alias in node.names:
                if alias.name in forbidden_names:
                    ast_hits.append(f"AST_IMPORTFROM_NAME:{alias.name}:{node.lineno}")
        elif isinstance(node, ast.Subscript):
            if isinstance(node.slice, ast.Slice) and isinstance(node.slice.step, ast.Name):
                ast_hits.append(f"AST_SLICE_STEP_VAR:{node.slice.step.id}:{node.lineno}")

    forbidden_patterns = [
        r"\b" + "build_" + "spf" + r"\b",
        r"\b" + "pure_" + "gcd" + r"\b",
        r"\b" + "my_" + "gcd" + r"\b",
        r"\b" + "gcd_" + "exec" + r"\b",
        r"\b" + "lpf_" + "arr" + r"\b",
        r"\b" + "spf_" + "arr" + r"\b",
        r"\b" + "spf_" + "table" + r"\b",
        r"\b" + "math" + r"\." + "gcd" + r"\b",
        r"\b" + "np" + r"\." + "gcd" + r"\b",
        r"\b" + "mp" + r"\." + "e1" + r"\b",
        r"\b" + "mobius_" + "table_1d" + r"\b",
        r"\b" + "Akat" + "suka" + r"\b",
        r"\b" + "ES_" + "Zeros" + r"\b",
        r"\b" + "ES" + "Zeros" + r"\b",
        r"\b" + "Fiber" + "Space" + r"\b",
        r"\b" + "Five" + "UP" + r"\b",
        r"\b" + "rosser" + "_iwaniec" + r"\b",
        r"\b" + "selberg" + "_F" + r"\b",
        r"\b" + "buchstab" + "_f" + r"\b",
        r"\b" + "F_" + "upper" + r"\b",
        r"\b" + "f_" + "lower" + r"\b",
        r"\b" + "sieve_" + "upper" + r"\b",
        r"\b" + "sieve_" + "lower" + r"\b",
        r"\b" + "e_" + "gamma" + r"\b",
        r"\b" + "harm_" + "sum" + r"\b",
        r"\b" + "e_" + "gamma" + r"\s*\*\s*" + "harm_" + "sum" + r"\b",
        r"\b" + "w_" + "42" + r"\b",
        r"\b" + "y_damp_" + "42" + r"\b",
        r"Y\^\{-?" + "w" + "_42" + r"\}",
        r"\b" + "sym" + r"py\.(ntheory|isprime|factorint|primerange|totient|mobius|gcd|divisors)\b",
        r"\.c" + r"sv\b",
    ]
    py_only_patterns = [
        r"\b" + "pow" + r"\s*\([^,)]+,[^,)]+,[^,)]+\)",
        r"denom\s*=\s*\(?\s*q\s*-\s*1\s*\)?",
        r"1(\.0)?\s*/\s*\(\s*q\s*-\s*1\s*\)",
        r"\[[^\]]*::\s*[a-zA-Z_]\w*\s*\]",
        r"\b" + "lpf" + r"\[[^\]]+\]\s*==\s*[a-zA-Z_]\w*",
    ]

    files_scanned: List[str] = []
    regex_hits: List[str] = []
    for fname in owned_names:
        fpath = lab_dir / fname
        if not fpath.is_file():
            continue
        files_scanned.append(fname)
        content = fpath.read_text(encoding="utf-8")
        pats = forbidden_patterns + (py_only_patterns if fpath.suffix == ".py" else [])
        for pat in pats:
            for m in re.finditer(pat, content):
                regex_hits.append(f"REGEX:{fname}:{m.group(0)}")

    total_hits = len(ast_hits) + len(regex_hits)
    return {
        "files_scanned": files_scanned,
        "ast_hits": ast_hits,
        "regex_hits": regex_hits,
        "total_forbidden_hits": total_hits,
        "audit_passed": total_hits == 0,
    }


def main() -> None:
    t0 = time.perf_counter()
    lab_dir = Path(__file__).resolve().parent
    receipts = NativeOperatorReceipts()

    t_p0 = time.perf_counter()
    primes_le_5050 = generate_primes_pure_pulse(5050, receipts)
    anchor_a = 720  # 6!
    wave0_slots = build_wave0_coprime_slots(anchor_a, receipts)
    assert len(wave0_slots) == 192
    t_primes = time.perf_counter() - t_p0

    scales = [50, 100, 316, 1000, 3162, 5000]
    scale_results: Dict[str, Any] = {}
    sum_tz4_cards = 0
    t_scales_total = 0.0

    for s_val in scales:
        ts0 = time.perf_counter()
        tz4_elems, factors_map, coords_map = generate_tz4_wave_raster(
            s_val, primes_le_5050, anchor_a, wave0_slots, receipts
        )
        sum_tz4_cards += len(tz4_elems)
        ef_res = verify_exact_flicker_and_model_b(
            s_val, tz4_elems, factors_map, coords_map, primes_le_5050, anchor_a, receipts
        )
        h_lpf_counts = ef_res.pop("h_lpf_counts")
        ef_res.pop("species_map")

        budget_res = compute_worthz_and_type1_budgets(
            s_val, tz4_elems, factors_map, h_lpf_counts, primes_le_5050, receipts
        )
        dt_s = time.perf_counter() - ts0
        t_scales_total += dt_s
        scale_results[str(s_val)] = {
            "elapsed_s": round(dt_s, 4),
            "exact_flicker_and_modelB": ef_res,
            "disjoint_and_type1_budgets": budget_res,
        }

    # Verify live carrier check volume requirement: `wave_shear_live_carrier_checks >= sum |T_{z4}|`
    assert receipts.wave_shear_live_carrier_checks >= sum_tz4_cards

    # Read-only comparison against Run 8 `RESEARCH_LOG.md` benchmark (`0.930942` at S = 5000)
    run8_5000_cs_ratio = 0.930942
    r81_5000_budget = scale_results["5000"]["disjoint_and_type1_budgets"]
    assert abs(r81_5000_budget["ratio_run8_CS_split"] - run8_5000_cs_ratio) < 1e-5

    receipt_dict = receipts.to_dict()
    assert all(v > 0 for v in receipt_dict.values()), f"Zero receipt counter: {receipt_dict}"

    elapsed = time.perf_counter() - t0
    receipt: Dict[str, Any] = {
        "run_id": "Run8.1-EFT-Native-Refit-Lab-R8.1-W1",
        "elapsed_seconds": round(elapsed, 4),
        "timings_seconds": {
            "pure_pulse_primes_and_wave0": round(t_primes, 4),
            "legendre_scales_total": round(t_scales_total, 4),
        },
        "sum_tz4_cardinalities": sum_tz4_cards,
        "native_operator_receipts": receipt_dict,
        "scale_results": scale_results,
        "run8_comparison_5000": {
            "run8_all_band_CS_ratio_readonly": run8_5000_cs_ratio,
            "run8_1_reproduced_CS_split_ratio": r81_5000_budget["ratio_run8_CS_split"],
            "run8_1_exact_O_actual_ratio": r81_5000_budget["ratio_exact_O_actual"],
            "run8_1_exact_3S1_ratio": r81_5000_budget["ratio_exact_3S1"],
            "run8_1_hybrid_QloCS_QhiSigned_ratio": r81_5000_budget["ratio_hybrid_signed"],
            "run8_1_hybrid_QloCS_QhiAbsTotal_ratio": r81_5000_budget["ratio_hybrid_abs_total"],
            "run8_1_hybrid_QloCS_QhiBandAbs_ratio": r81_5000_budget["ratio_hybrid_band_abs"],
            "run8_1_hybrid_QloCS_k2Only_ratio": r81_5000_budget["ratio_hybrid_k2_only"],
            "run8_1_disjoint_lpf_frac_of_T": r81_5000_budget["disjoint_lpf_frac_of_T"],
        },
        "self_audit_nff_law_2c": {},
        "all_checks_ok": False,
    }

    receipt_path = lab_dir / "receipt_r8_1_w1.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    # Pass 1 self-audit
    audit1 = self_audit_owned_files(lab_dir, Path(__file__).resolve())
    assert audit1["audit_passed"], f"Pass 1 self-audit failed: {audit1}"

    receipt["self_audit_nff_law_2c"] = audit1
    receipt["all_checks_ok"] = bool(
        audit1["audit_passed"]
        and all(v > 0 for v in receipt_dict.values())
        and receipts.wave_shear_live_carrier_checks >= sum_tz4_cards
    )
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    # Pass 2 self-audit after final write
    audit2 = self_audit_owned_files(lab_dir, Path(__file__).resolve())
    assert audit2["audit_passed"], f"Pass 2 self-audit failed: {audit2}"

    print(
        f"R8.1-W1 OK in {elapsed:.3f}s | sum|Tz4|={sum_tz4_cards} | "
        f"wave_shear_checks={receipts.wave_shear_live_carrier_checks} | "
        f"audit_passed={audit2['audit_passed']} hits={audit2['total_forbidden_hits']}"
    )
    for s_val in scales:
        b = scale_results[str(s_val)]["disjoint_and_type1_budgets"]
        print(
            f"  S={s_val:4d}: |T|={b['T_card']:4d} pi={b['pi_shell']:3d} "
            f"LPF/T={b['disjoint_lpf_frac_of_T']:.4f} "
            f"O_act={b['ratio_exact_O_actual']:.4f} "
            f"Run8CS={b['ratio_run8_CS_split']:.4f} "
            f"HybSigned={b['ratio_hybrid_signed']:.4f} "
            f"HybAbs={b['ratio_hybrid_abs_total']:.4f} "
            f"HybBandAbs={b['ratio_hybrid_band_abs']:.4f} "
            f"HybK2={b['ratio_hybrid_k2_only']:.4f}"
        )


if __name__ == "__main__":
    main()
